//  This file is part of par2cmdline (a PAR 2.0 compatible file verification and
//  repair tool). See http://parchive.sourceforge.net for details of PAR 2.0.
//
//  Copyright (c) 2003 Peter Brian Clements
//  Copyright (c) 2019 Michael D. Nahas
//
//  par2cmdline is free software; you can redistribute it and/or modify
//  it under the terms of the GNU General Public License as published by
//  the Free Software Foundation; either version 2 of the License, or
//  (at your option) any later version.
//
//  par2cmdline is distributed in the hope that it will be useful,
//  but WITHOUT ANY WARRANTY; without even the implied warranty of
//  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
//  GNU General Public License for more details.
//
//  You should have received a copy of the GNU General Public License
//  along with this program; if not, write to the Free Software
//  Foundation, Inc., 59 Temple Place, Suite 330, Boston, MA  02111-1307  USA

#include "libpar2internal.h"
#include "hasher.h"
#include <condition_variable>
#include <thread>

#ifdef _MSC_VER
#ifdef _DEBUG
#undef THIS_FILE
static char THIS_FILE[]=__FILE__;
#define new DEBUG_NEW
#endif
#endif

Par2CreatorSourceFile::Par2CreatorSourceFile(void)
{
  descriptionpacket = 0;
  verificationpacket = 0;
  diskfile = 0;
  filesize = 0;
  //diskfilename;
  //parfilename;
  blockcount = 0;
  hasher = HasherInput_Create();
  hashes_finished = false;
}

Par2CreatorSourceFile::~Par2CreatorSourceFile(void)
{
  delete descriptionpacket;
  delete verificationpacket;
  delete diskfile;
  hasher->destroy();
}

// Open the source file, compute the MD5 Hash of the whole file and the first
// 16k of the file, and then compute the FileId and store the results
// in a file description packet and a file verification packet.

bool Par2CreatorSourceFile::Open(NoiseLevel noiselevel, std::ostream &sout, std::ostream &serr, const std::string &extrafile, u64 blocksize, bool deferhashcomputation, std::string basepath, MTProgressMeter<u64> &progress, std::mutex &output_lock, bool allow_large_helper)
{
  // Get the filename and filesize
  diskfilename = extrafile;
  filesize = DiskFile::GetFileSize(extrafile);

  // Work out how many blocks the file will be sliced into
  blockcount = (u32)((filesize + blocksize-1) / blocksize);

  // Determine what filename to record in the PAR2 files
  parfilename = diskfilename;
  parfilename.erase(0, basepath.length());
  parfilename = DescriptionPacket::TranslateFilenameFromLocalToPar2(sout, serr, noiselevel, parfilename);

  // Create the Description and Verification packets
  descriptionpacket = new DescriptionPacket;
  descriptionpacket->Create(parfilename, filesize);

  verificationpacket = new VerificationPacket;
  verificationpacket->Create(blockcount);

  // Create the diskfile object
  diskfile  = new DiskFile(sout, serr, output_lock);

  // Open the source file
  if (!diskfile->Open(diskfilename, filesize))
    return false;

  // Do we want to defer the computation of the full file hash, and
  // the block crc and hashes. This is only permitted if there
  // is sufficient memory available to create all recovery blocks
  // in one pass of the source files (i.e. chunksize == blocksize)
  if (deferhashcomputation)
  {
    // Read the first 16k of the source file into a stack buffer
    size_t buffersize = 16 * 1024;
    if (buffersize > filesize)
      buffersize = (size_t)filesize;
    char buffer[16 * 1024];

    // Read the data from the file
    if (!diskfile->Read(0, buffer, buffersize))
    {
      diskfile->Close();
      return false;
    }

    // Compute the hash of the data read from the file
    MD5Context context;
    context.Update(buffer, buffersize);
    MD5Hash hash;
    context.Final(hash);

    // Store the hash in the descriptionpacket and compute the file id
    descriptionpacket->Hash16k(hash);

    // Compute the fileid and store it in the verification packet.
    descriptionpacket->ComputeFileId();
    verificationpacket->FileId(descriptionpacket->FileId());
  }
  else if (allow_large_helper &&
           filesize >= 32ULL * 1024 * 1024)
  {
    if (!ComputeLargeBlockHashes(diskfile, blocksize, true,
                                 (noiselevel > nlQuiet) ? &progress : nullptr,
                                 std::function<bool(u64)>(),
                                 std::function<void(u64)>()))
    {
      diskfile->Close();
      return false;
    }
  }
  else
  {
    // Initialise a buffer to read the source file
    size_t buffersize = (blocksize >= 4 * 1024 * 1024) ? (4 * 1024 * 1024) : (1024 * 1024);
    if (buffersize > std::min(blocksize,filesize))
      buffersize = (size_t)std::min(blocksize,filesize);
    char *buffer = new char[buffersize];

    // Get ready to start reading source file to compute the hashes and crcs
    u64 offset = 0;
    u32 blocknumber = 0;
    u64 need = blocksize;

    MD5Context hash16kcontext;

    // Whilst we have not reached the end of the file
    while (offset < filesize)
    {
      // Work out how much we can read
      size_t want = (size_t)std::min(filesize-offset, (u64)buffersize);

      // Read some data from the file into the buffer
      if (!diskfile->Read(offset, buffer, want))
      {
        diskfile->Close();
        delete [] buffer;
        return false;
      }

      // Whilst we haven't passed the 16k boundary, compute the 16k hash
      if (offset < 16384)
      {
        hash16kcontext.Update(buffer, (size_t)std::min(want, (size_t)(16384-offset)));
        // If the new data passes the 16k boundary, compute the 16k hash for the file
        if (offset + want >= 16384)
        {
          MD5Hash hash;
          hash16kcontext.Final(hash);

          // Store the 16k hash in the file description packet
          descriptionpacket->Hash16k(hash);
        }
      }

      // Get ready to update block hashes and crcs
      u32 used = 0;

      // Whilst we have not used all of the data we just read
      while (used < want)
      {
        // How much of it can we use for the current block
        u32 use = (u32)std::min(need, (u64)(want-used));

        hasher->update(&buffer[used], use);

        used += use;
        need -= use;

        // Have we finished the current block
        if (need == 0)
        {
          MD5Hash blockhash;
          u32 blockcrc = HasherGetBlock(hasher, blockhash);

          // Store the block hash and block crc in the file verification packet.
          verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);

          blocknumber++;

          // More blocks
          if (blocknumber < blockcount)
          {
            need = blocksize;
          }
        }
      }

      if (noiselevel > nlQuiet)
        progress.Add(want);

      offset += want;
    }

    // Did we finish the last block
    if (need > 0)
    {
      MD5Hash blockhash;
      u32 blockcrc = HasherGetBlock(hasher, blockhash, need);

      // Store the block hash and block crc in the file verification packet.
      verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);

      blocknumber++;
    }

    // Finish computing the file hash.
    MD5Hash filehash;
    hasher->end(filehash.hash);

    // Store the file hash in the file description packet.
    descriptionpacket->HashFull(filehash);

    // Did we compute the 16k hash.
    if (offset < 16384)
    {
      // Store the 16k hash in the file description packet.
      descriptionpacket->Hash16k(filehash);
    }

    delete [] buffer;

    // Compute the fileid and store it in the verification packet.
    descriptionpacket->ComputeFileId();
    verificationpacket->FileId(descriptionpacket->FileId());
  }

  return true;
}

bool Par2CreatorSourceFile::InitPrecomputedSingleBlock(NoiseLevel noiselevel,
                                                       std::ostream &sout,
                                                       std::ostream &serr,
                                                       const std::string &extrafile,
                                                       u64 _filesize,
                                                       std::string basepath,
                                                       DiskFile *preopened_diskfile,
                                                       const MD5Hash &filehash,
                                                       const MD5Hash &hash16k,
                                                       const MD5Hash &blockhash,
                                                       u32 blockcrc)
{
  diskfilename = extrafile;
  filesize = _filesize;
  blockcount = 1;

  parfilename = diskfilename;
  parfilename.erase(0, basepath.length());
  parfilename = DescriptionPacket::TranslateFilenameFromLocalToPar2(sout, serr, noiselevel, parfilename);

  descriptionpacket = new DescriptionPacket;
  descriptionpacket->Create(parfilename, filesize);

  verificationpacket = new VerificationPacket;
  verificationpacket->Create(blockcount);

  diskfile = preopened_diskfile;

  descriptionpacket->HashFull(filehash);
  descriptionpacket->Hash16k(hash16k);
  descriptionpacket->ComputeFileId();
  verificationpacket->FileId(descriptionpacket->FileId());
  verificationpacket->SetBlockHashAndCRC(0, blockhash, blockcrc);
  hashes_finished = true;
  return true;
}

void Par2CreatorSourceFile::Close(void)
{
  diskfile->Close();
}


void Par2CreatorSourceFile::RecordCriticalPackets(std::list<CriticalPacket*> &criticalpackets)
{
  // Add the file description packet and file verification packet to
  // the critical packet list.
  criticalpackets.push_back(descriptionpacket);
  criticalpackets.push_back(verificationpacket);
}

bool Par2CreatorSourceFile::CompareLess(const Par2CreatorSourceFile* const &left, const Par2CreatorSourceFile* const &right)
{
  // Sort source files based on fileid
  return left->descriptionpacket->FileId() < right->descriptionpacket->FileId();
}

const MD5Hash& Par2CreatorSourceFile::FileId(void) const
{
  // Get the file id hash
  return descriptionpacket->FileId();
}

void Par2CreatorSourceFile::InitialiseSourceBlocks(std::vector<DataBlock>::iterator &sourceblock, u64 blocksize)
{
  for (u32 blocknum=0; blocknum<blockcount; blocknum++)
  {
    // Configure each source block to an appropriate offset and length within the source file.
    sourceblock->SetLocation(diskfile,                                       // file
                             blocknum * blocksize);                          // offset
    sourceblock->SetLength(std::min(blocksize, filesize - (u64)blocknum * blocksize)); // length
    sourceblock++;
  }
}

void Par2CreatorSourceFile::UpdateHashes(u32 blocknumber, const void *buffer, size_t length)
{
  // Requires: deferhashcomputation must've been true

  // Update the hashes, but don't go beyond the end of the file
  const u64 len = filesize - (u64) blocknumber * (u64) length;
  size_t zeropad = 0;
  if ((u64)length > len)
  {
    zeropad = length - len;
    length = (size_t)(len);
  }

  // Compute the crc and hash of the data
  hasher->update(buffer, length);
  MD5Hash blockhash;
  u32 blockcrc = HasherGetBlock(hasher, blockhash, zeropad);

  // Store the results in the verification packet
  verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
}

#ifdef PARPAR_ENABLE_HASHER_MD5CRC
bool Par2CreatorSourceFile::UpdateHashesDeferredZeroPad(u32 blocknumber,
                                                        const void *buffer,
                                                        size_t length,
                                                        uint32_t out_state[4],
                                                        u32 &out_crc,
                                                        u64 &out_zero_blocks)
{
  const u64 len = filesize - (u64)blocknumber * (u64)length;
  size_t zeropad = 0;
  if ((u64)length > len)
  {
    zeropad = length - (size_t)len;
    length = (size_t)len;
  }

  hasher->update(buffer, length);
  if (zeropad >= 256 * 1024)
  {
    out_crc = hasher->extractBlockStateForZeroPad(out_state, zeropad, out_zero_blocks);
    return true;
  }

  MD5Hash blockhash;
  u32 blockcrc = HasherGetBlock(hasher, blockhash, zeropad);
  verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
  return false;
}

void Par2CreatorSourceFile::SetBlockHashAndCRC(u32 blocknumber, const MD5Hash &blockhash, u32 blockcrc)
{
  verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
}
#endif

void Par2CreatorSourceFile::FinishHashes(void)
{
  // Requires: deferhashcomputation must've been true
  if (hashes_finished)
    return;

  // Finish computation of the full file hash
  MD5Hash hash;
  hasher->end(hash.hash);

  // Store it in the description packet
  descriptionpacket->HashFull(hash);
  hashes_finished = true;
}

bool Par2CreatorSourceFile::ComputeLargeBlockHashes(DiskFile *reader_df,
                                                    u64 blocksize,
                                                    bool compute_16k,
                                                    MTProgressMeter<u64> *progress,
                                                    const std::function<bool(u64)> &wait_for_bytes,
                                                    const std::function<void(u64)> &on_bytes_hashed)
{
  // Two-stage streaming pipeline: overlap sequential 2 MiB reads in reader_th
  // with single-pass HasherInput (md5x2 + CRC32) on this thread across a 6 MiB
  // ring buffer. Keeps working set in L3 cache and halves hashing CPU time.
  const size_t kNumSlots = 3;
  const size_t slice_size = (size_t)std::min<u64>(2ULL * 1024 * 1024, filesize);
  const u64 num_slices = (filesize + slice_size - 1) / slice_size;
  std::unique_ptr<char[]> ring_mem(new char[kNumSlots * slice_size]);
  size_t slot_len[kNumSlots] = {0, 0, 0};

  std::mutex p_mtx;
  std::condition_variable p_cv;
  u64 loaded_count = 0;
  u64 retired_count = 0;
  bool read_ok = true;
  bool stop = false;

  std::thread reader_th([&]() {
    u64 offset = 0;
    for (u64 s = 0; s < num_slices; ++s)
    {
      {
        std::unique_lock<std::mutex> lk(p_mtx);
        p_cv.wait(lk, [&]() { return stop || (s - retired_count < kNumSlots); });
        if (stop)
          break;
      }

      size_t want = (size_t)std::min<u64>(slice_size, filesize - offset);
      if (wait_for_bytes && !wait_for_bytes(offset + want))
      {
        {
          std::lock_guard<std::mutex> lk(p_mtx);
          read_ok = false;
        }
        p_cv.notify_all();
        break;
      }

      const size_t slot = (size_t)(s % kNumSlots);
      char *dst = ring_mem.get() + slot * slice_size;
      if (!reader_df->Read(offset, dst, want))
      {
        {
          std::lock_guard<std::mutex> lk(p_mtx);
          read_ok = false;
        }
        p_cv.notify_all();
        break;
      }
      slot_len[slot] = want;

      {
        std::lock_guard<std::mutex> lk(p_mtx);
        loaded_count = s + 1;
      }
      p_cv.notify_all();
      offset += want;
    }
  });

  struct PipelineGuard
  {
    std::mutex &mtx;
    std::condition_variable &cv;
    bool &stop_flag;
    std::thread &th;
    ~PipelineGuard()
    {
      {
        std::lock_guard<std::mutex> lk(mtx);
        stop_flag = true;
      }
      cv.notify_all();
      if (th.joinable()) th.join();
    }
  } pipeline_guard{p_mtx, p_cv, stop, reader_th};

  hasher->reset();
  MD5Single md5_16k;
  u64 hashed16k = 0;
  u32 blocknumber = 0;
  u64 need = blocksize;

  for (u64 s = 0; s < num_slices; ++s)
  {
    {
      std::unique_lock<std::mutex> lk(p_mtx);
      p_cv.wait(lk, [&]() { return !read_ok || loaded_count > s; });
      if (loaded_count <= s)
        return false;
    }

    const size_t slot = (size_t)(s % kNumSlots);
    const char *src = ring_mem.get() + slot * slice_size;
    const size_t want = slot_len[slot];

    if (compute_16k && hashed16k < 16384)
    {
      size_t take16k = (size_t)std::min<u64>(16384 - hashed16k, want);
      md5_16k.update(src, take16k);
      hashed16k += take16k;
    }

    size_t used = 0;
    while (used < want)
    {
      size_t use = (size_t)std::min<u64>(need, want - used);
      hasher->update(src + used, use);
      used += use;
      need -= use;

      if (need == 0)
      {
        MD5Hash blockhash;
        u32 blockcrc = HasherGetBlock(hasher, blockhash);
        verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
        blocknumber++;
        if (blocknumber < blockcount)
          need = blocksize;
      }
    }

    if (progress)
      progress->Add(want);
    if (on_bytes_hashed)
      on_bytes_hashed(want);

    {
      std::lock_guard<std::mutex> lk(p_mtx);
      retired_count = s + 1;
    }
    p_cv.notify_all();
  }

  if (need > 0 && blocknumber < blockcount)
  {
    MD5Hash blockhash;
    u32 blockcrc = HasherGetBlock(hasher, blockhash, need);
    verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
  }

  MD5Hash filehash;
  hasher->end(filehash.hash);
  descriptionpacket->HashFull(filehash);

  if (compute_16k)
  {
    MD5Hash hash16k;
    if (filesize < 16384)
      hash16k = filehash;
    else
      md5_16k.end(hash16k.hash);
    descriptionpacket->Hash16k(hash16k);
    descriptionpacket->ComputeFileId();
    verificationpacket->FileId(descriptionpacket->FileId());
  }

  hashes_finished = true;
  return true;
}

bool Par2CreatorSourceFile::ComputeDeferredHashes(u64 blocksize,
                                                  std::ostream &sout,
                                                  std::ostream &serr,
                                                  std::mutex &output_lock,
                                                  bool allow_helper_thread,
                                                  const std::function<bool(u64)> &wait_for_bytes,
                                                  const std::function<void(u64)> &on_bytes_hashed)
{
  if (filesize == 0)
  {
    MD5Single file_md5;
    MD5Hash hash;
    file_md5.end(hash.hash);
    descriptionpacket->HashFull(hash);
    hashes_finished = true;
    return true;
  }

  DiskFile reader(sout, serr, output_lock);
  if (!reader.Open(diskfilename, filesize))
    return false;

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
  if (allow_helper_thread &&
      blocksize <= 4 * 1024 * 1024 &&
      blockcount >= 32 &&
      filesize >= 4 * 1024 * 1024)
  {
    const size_t target_batch_mem = 4 * 1024 * 1024;
    const u32 batch_blocks = std::min<u32>(32, std::max<u32>(1, (u32)(target_batch_mem / blocksize)));
    const size_t batch_bytes = (size_t)std::min<u64>((u64)batch_blocks * blocksize, filesize);

    auto hash_block_batch = [this, blocksize](const u8 *data, size_t data_len, u32 start_block, u32 num_blocks,
                                              std::unique_ptr<MD5Multi> &mb, u32 &mb_lanes) {
      u32 full_blocks = (u32)(data_len / blocksize);
      if (full_blocks > num_blocks)
        full_blocks = num_blocks;

      if (full_blocks >= 2)
      {
        if (!mb || mb_lanes != full_blocks)
        {
          mb.reset(new MD5Multi((int)full_blocks));
          mb_lanes = full_blocks;
        }
        else
        {
          mb->reset();
        }

        const void *ptrs[32];
        for (u32 i = 0; i < full_blocks; ++i)
          ptrs[i] = data + (size_t)i * (size_t)blocksize;

        mb->update(ptrs, (size_t)blocksize);
        mb->end();

        MD5Hash hashes[32];
        mb->get(hashes);

        for (u32 i = 0; i < full_blocks; ++i)
        {
          u32 crc = CRCCompute((size_t)blocksize, ptrs[i]);
          verificationpacket->SetBlockHashAndCRC(start_block + i, hashes[i], crc);
        }
      }
      else if (full_blocks == 1)
      {
        MD5Hash h;
        u32 crc = MD5CRC_Calc(data, (size_t)blocksize, 0, h.hash);
        verificationpacket->SetBlockHashAndCRC(start_block, h, crc);
      }

      if (full_blocks < num_blocks)
      {
        size_t rem_off = (size_t)full_blocks * (size_t)blocksize;
        size_t rem_len = data_len - rem_off;
        size_t zeropad = (size_t)blocksize - rem_len;
        MD5Hash h;
        u32 crc = MD5CRC_Calc(data + rem_off, rem_len, zeropad, h.hash);
        verificationpacket->SetBlockHashAndCRC(start_block + full_blocks, h, crc);
      }
    };

    MD5Single file_md5;

    std::unique_ptr<u8[]> bufs[2];
    bufs[0].reset(new u8[batch_bytes]);
    bufs[1].reset(new u8[batch_bytes]);

    std::mutex h_mu;
    std::condition_variable h_cv;
    bool h_has_work = false;
    bool h_stop = false;
    int h_buf_idx = 0;
    size_t h_data_len = 0;
    u32 h_start_block = 0;
    u32 h_num_blocks = 0;

    std::thread helper([&]() {
      std::unique_ptr<MD5Multi> mb;
      u32 mb_lanes = 0;
      for (;;)
      {
        int bi = 0;
        size_t dlen = 0;
        u32 sblk = 0;
        u32 nblk = 0;
        {
          std::unique_lock<std::mutex> lk(h_mu);
          h_cv.wait(lk, [&]() { return h_has_work || h_stop; });
          if (!h_has_work && h_stop)
            break;
          bi = h_buf_idx;
          dlen = h_data_len;
          sblk = h_start_block;
          nblk = h_num_blocks;
        }

        hash_block_batch(bufs[bi].get(), dlen, sblk, nblk, mb, mb_lanes);

        {
          std::lock_guard<std::mutex> lk(h_mu);
          h_has_work = false;
        }
        h_cv.notify_one();
      }
    });

    bool ok = true;
    u64 offset = 0;
    u32 block_idx = 0;
    int cur = 0;

    while (offset < filesize)
    {
      size_t want = (size_t)std::min<u64>(batch_bytes, filesize - offset);
      if (wait_for_bytes && !wait_for_bytes(offset + want))
      {
        ok = false;
        break;
      }
      if (!reader.Read(offset, bufs[cur].get(), want))
      {
        ok = false;
        break;
      }

      u32 cnt = std::min<u32>(batch_blocks, blockcount - block_idx);

      // Wait for previous helper job (reading bufs[cur ^ 1]) before submitting bufs[cur].
      {
        std::unique_lock<std::mutex> lk(h_mu);
        h_cv.wait(lk, [&]() { return !h_has_work; });
        h_buf_idx = cur;
        h_data_len = want;
        h_start_block = block_idx;
        h_num_blocks = cnt;
        h_has_work = true;
      }
      h_cv.notify_one();

      // Both file_md5 and helper read bufs[cur] concurrently without mutation.
      file_md5.update(bufs[cur].get(), want);
      if (on_bytes_hashed)
        on_bytes_hashed(want);

      offset += want;
      block_idx += cnt;
      cur ^= 1;
    }

    {
      std::unique_lock<std::mutex> lk(h_mu);
      h_cv.wait(lk, [&]() { return !h_has_work; });
      h_stop = true;
    }
    h_cv.notify_one();
    helper.join();
    reader.Close();

    if (!ok)
      return false;

    MD5Hash hash;
    file_md5.end(hash.hash);
    descriptionpacket->HashFull(hash);
    hashes_finished = true;
    return true;
  }
#endif

  // Pipeline large files (>= 32 MiB): overlap 2 MiB sequential reads with
  // single-pass HasherInput (md5x2 + CRC32) in a 6 MiB ring buffer.
  if (allow_helper_thread &&
      filesize >= 32ULL * 1024 * 1024)
  {
    bool ok = ComputeLargeBlockHashes(&reader, blocksize, false, nullptr, wait_for_bytes, on_bytes_hashed);
    reader.Close();
    return ok;
  }

  // Single-threaded HasherInput (md5x2 + CRC32) path for smaller files or when
  // helper prefetch is disabled.
  size_t buffersize = (size_t)std::min<u64>((blocksize >= 4 * 1024 * 1024) ? (2 * 1024 * 1024) : (1024 * 1024),
                                            filesize);
  std::unique_ptr<char[]> buffer(new char[buffersize]);
  hasher->reset();
  u64 offset = 0;
  u32 blocknumber = 0;
  u64 need = blocksize;

  while (offset < filesize)
  {
    size_t want = (size_t)std::min<u64>(filesize - offset, buffersize);
    if (wait_for_bytes && !wait_for_bytes(offset + want))
    {
      reader.Close();
      return false;
    }
    if (!reader.Read(offset, buffer.get(), want))
    {
      reader.Close();
      return false;
    }

    size_t used = 0;
    while (used < want)
    {
      size_t use = (size_t)std::min<u64>(need, want - used);
      hasher->update(buffer.get() + used, use);
      used += use;
      need -= use;
      if (need == 0)
      {
        MD5Hash blockhash;
        u32 blockcrc = HasherGetBlock(hasher, blockhash);
        verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
        blocknumber++;
        if (blocknumber < blockcount)
          need = blocksize;
      }
    }
    if (on_bytes_hashed)
      on_bytes_hashed(want);
    offset += want;
  }

  if (need > 0 && blocknumber < blockcount)
  {
    MD5Hash blockhash;
    u32 blockcrc = HasherGetBlock(hasher, blockhash, need);
    verificationpacket->SetBlockHashAndCRC(blocknumber, blockhash, blockcrc);
  }

  MD5Hash hash;
  hasher->end(hash.hash);
  descriptionpacket->HashFull(hash);
  hashes_finished = true;
  reader.Close();
  return true;
}
