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
#include "foreach_parallel.h"
#include <condition_variable>
#include <deque>

#ifdef _MSC_VER
#ifdef _DEBUG
#undef THIS_FILE
static char THIS_FILE[]=__FILE__;
#define new DEBUG_NEW
#endif
#endif


// static variable
u32 Par2Creator::filethreads = _FILE_THREADS;


Par2Creator::Par2Creator(std::ostream &sout, std::ostream &serr, const NoiseLevel noiselevel)
: sout(sout)
, serr(serr)
, noiselevel(noiselevel)
, blocksize(0)
, chunksize(0)
, transferbuffer(0)
, transferbuffer_bytes(0)

, sourcefilecount(0)
, sourceblockcount(0)

, largestfilesize(0)
, recoveryfilescheme(scUnknown)
, recoveryfilecount(0)
, recoveryblockcount(0)
, firstrecoveryblock(0)

, mainpacket(0)
, creatorpacket(0)

, sourcefiles()
, sourceblocks()
, recoveryfiles()
, recoverypackets()
, criticalpackets()
, criticalpacketentries()

, deferhashcomputation(false)
, effective_nthreads(1)
, auto_filethreads(false)
, iomode(ioAuto)
, enableprefetch(true)
, process_memorylimit(0)
, transfer_buffers(NUM_TRANSFER_BUFFERS)
{
  setup_hasher();
}

Par2Creator::~Par2Creator(void)
{
  delete mainpacket;
  delete creatorpacket;

  delete [] (u8*)transferbuffer;

  parpar.deinit();

  std::vector<Par2CreatorSourceFile*>::iterator sourcefile = sourcefiles.begin();
  while (sourcefile != sourcefiles.end())
  {
    delete *sourcefile;
    ++sourcefile;
  }
}

Result Par2Creator::Process(
			    const size_t memorylimit,
			    const std::string &basepath,
			    const u32 nthreads,
			    const u32 _filethreads,
			    const std::string &parfilename,
			    const std::vector<std::string> &_extrafiles,
			    const u64 _blocksize,
			    const u32 _firstblock,
			    const Scheme _recoveryfilescheme,
			    const u32 _recoveryfilecount,
			    const u32 _recoveryblockcount,
			    const IOMode _iomode,
			    const bool _enableprefetch)
{
  effective_nthreads = nthreads ? nthreads : std::max<u32>(1, std::thread::hardware_concurrency());
  auto_filethreads = (_filethreads == 0);
  filethreads = _filethreads ? _filethreads : effective_nthreads;
  iomode = _iomode;
  enableprefetch = _enableprefetch;
  process_memorylimit = memorylimit;

  if (!CheckBasepath(parfilename))
    return eFileIOError;

  // Get information from commandline
  blocksize = _blocksize;
  const std::vector<std::string> extrafiles = _extrafiles;
  sourcefilecount = (u32)extrafiles.size();
  recoveryblockcount = _recoveryblockcount;
  recoveryfilecount = _recoveryfilecount;
  firstrecoveryblock = _firstblock;
  recoveryfilescheme = _recoveryfilescheme;

  // Compute block size from block count or vice versa depending on which was
  // specified on the command line
  if (!ComputeBlockCount(extrafiles))
    return eInvalidCommandLineArguments;

  // Determine how many recovery files to create.
  if (!ComputeRecoveryFileCount(sout,
				serr,
				&recoveryfilecount,
				recoveryfilescheme,
				recoveryblockcount,
				largestfilesize,
				blocksize)) {
    return eInvalidCommandLineArguments;
  }

  // Determine how much recovery data can be computed on one pass
  if (!CalculateProcessBlockSize(memorylimit))
    return eLogicError;

  if (recoveryblockcount > 0 && noiselevel >= nlDebug)
    sout << "[DEBUG] Process chunk size: " << chunksize << std::endl;

  // Init ParPar backend
  if (!parpar.init(chunksize, {{&parparcpu, 0, (size_t)chunksize}}))
    return eLogicError;
  if (nthreads != 0)
    parparcpu.setNumThreads(nthreads);

  // If there aren't many input blocks, restrict the submission batch size
  u32 inputbatch = 0;
  if (sourceblockcount < NUM_PARPAR_BUFFERS*2)
    inputbatch = (sourceblockcount + 1) / 2;
  if (!parparcpu.init(GF16_AUTO, inputbatch))
    return eMemoryError;

  if (noiselevel > nlQuiet)
  {
    // Display information.
    sout << "Block size: " << blocksize << "\n"
      "Source file count: " << sourcefilecount << "\n"
      "Source block count: " << sourceblockcount << "\n"
      "Recovery block count: " << recoveryblockcount << "\n"
      "Recovery file count: " << recoveryfilecount << "\n";
    if (noiselevel >= nlNoisy)
    {
      sout << "Data hash method: " << hasherInput_methodName()
        << "\nMultiply method: " << parparcpu.getMethodName() << '\n';
      if (noiselevel >= nlDebug)
      {
        sout << "[DEBUG] Compute tile size: " << parparcpu.getChunkLen()
          << "\n[DEBUG] Compute block grouping: " << parparcpu.getInputBatchSize() << '\n';
      }
    }
    sout << std::endl;
  }

  // Open all of the source files, compute the Hashes and CRC values, and store
  // the results in the file verification and file description packets.
  if (!OpenSourceFiles(extrafiles, basepath))
    return eFileIOError;

  // Create the main packet and determine the setid to use with all packets
  if (!CreateMainPacket())
    return eLogicError;

  // Create the creator packet.
  if (!CreateCreatorPacket())
    return eLogicError;

  // Initialise all of the source blocks ready to start reading data from the source files.
  if (!CreateSourceBlocks())
    return eLogicError;

  // Create all of the output files and allocate all packets to appropriate file offsets.
  if (!InitialiseOutputFiles(parfilename))
    return eFileIOError;

  if (recoveryblockcount > 0)
  {
    // Allocate memory buffers for reading and writing data to disk.
    if (!AllocateBuffers())
      return eMemoryError;

    // Set output exponents
    std::vector<u16> recoveryindices(recoveryblockcount);
    for (u16 i = 0; i < recoveryblockcount; i++)
      recoveryindices[i] = i + firstrecoveryblock;
    if (!parpar.setRecoverySlices(recoveryindices))
      return eMemoryError;

    // Set the total amount of data to be processed.
    ProgressMeter<u64> progress(sout, "Processing: ", blocksize * sourceblockcount);

    // Start at an offset of 0 within a block.
    u64 blockoffset = 0;
    while (blockoffset < blocksize) // Continue until the end of the block.
    {
      // Work out how much data to process this time.
      size_t blocklength = (size_t)std::min((u64)chunksize, blocksize-blockoffset);
      if (!parpar.setCurrentSliceSize(blocklength))
        return eMemoryError;

      // Read source data, process it through the RS matrix and write it to disk.
      if (!ProcessData(blockoffset, blocklength, progress))
        return eFileIOError;

      blockoffset += blocklength;
    }

    if (noiselevel > nlQuiet)
      sout << "Writing recovery packets" << std::endl;

    // Finish computation of the recovery packets and write the headers to disk.
    if (!WriteRecoveryPacketHeaders())
      return eFileIOError;

    // Finish computing the full file hash values of the source files
    if (!FinishFileHashComputation())
      return eLogicError;
  }

  // Fill in all remaining details in the critical packets.
  if (!FinishCriticalPackets())
    return eLogicError;

  if (noiselevel > nlQuiet)
    sout << "Writing verification packets" << std::endl;

  // Write all other critical packets to disk.
  if (!WriteCriticalPackets())
    return eFileIOError;

  // Close all files.
  if (!CloseFiles())
    return eFileIOError;

  if (noiselevel > nlSilent)
    sout << "Done" << std::endl;

  return eSuccess;
}

// Check basepath permission
bool Par2Creator::CheckBasepath(const std::string &parfilename)
{
  std::string checkfilename = parfilename + ".check.par2";
  std::unique_ptr<DiskFile> diskfile(new DiskFile(sout, serr, output_lock));
  size_t dummysize = 4096;

  if (!diskfile->Create(checkfilename, dummysize))
    return false;

  diskfile->Close();

  if (!diskfile->Delete())
    return false;

  return true;
}

// Compute block size from block count or vice versa depending on which was
// specified on the command line
bool Par2Creator::ComputeBlockCount(const std::vector<std::string> &extrafiles)
{
  FileSizeCache filesize_cache;

  largestfilesize = 0;
  for (std::vector<std::string>::const_iterator i=extrafiles.begin(); i!=extrafiles.end(); i++)
  {
    u64 filesize = filesize_cache.get(*i);
    if (largestfilesize < filesize)
    {
      largestfilesize = filesize;
    }
  }


  if (blocksize == 0)
  {
    serr << "ERROR: Block size was zero!" << std::endl;
    return false;
  }

  if (blocksize % 4 != 0)
  {
    serr << "ERROR: Block size was not a multiple of 4 bytes!" << std::endl;
    return false;
  }


  u64 count = 0;

  for (std::vector<std::string>::const_iterator i=extrafiles.begin(); i!=extrafiles.end(); i++)
  {
    count += (filesize_cache.get(*i) + blocksize-1) / blocksize;
  }

  if (count > 32768)
  {
    serr << "Block size is too small. It would require " << count << "blocks." << std::endl;
    return false;
  }

  sourceblockcount = (u32)count;

  return true;
}



// Determine how much recovery data can be computed on one pass
bool Par2Creator::CalculateProcessBlockSize(size_t memorylimit)
{
  // Are we computing any recovery blocks
  if (recoveryblockcount == 0)
  {
    chunksize = 0;

    deferhashcomputation = false;
  }
  else
  {
    // We use intermediary buffers to transfer data with, so include those in the limit calculation.
    // For large chunks (>= 8 MiB), 4 transfer slots suffice to keep I/O and hashing overlapped
    // while saving 4 * chunksize of RAM (and enabling larger chunks in multi-pass mode).
    transfer_buffers = (blocksize >= 8 * 1024 * 1024) ? 4 : NUM_TRANSFER_BUFFERS;
    u32 blockoverhead = transfer_buffers + std::min<u32>((u32)NUM_PARPAR_BUFFERS * 2, sourceblockcount + 1);

    // Would single pass processing use too much memory
    if (blocksize * (recoveryblockcount + blockoverhead) > memorylimit)
    {
      // Pick a size that is small enough
      chunksize = ~3 & (memorylimit / (recoveryblockcount + blockoverhead));
      if (chunksize < 8 * 1024 * 1024 && transfer_buffers < NUM_TRANSFER_BUFFERS)
      {
        transfer_buffers = NUM_TRANSFER_BUFFERS;
        blockoverhead = transfer_buffers + std::min<u32>((u32)NUM_PARPAR_BUFFERS * 2, sourceblockcount + 1);
        chunksize = ~3 & (memorylimit / (recoveryblockcount + blockoverhead));
      }

      deferhashcomputation = false;
    }
    else
    {
      chunksize = (size_t)blocksize;

      deferhashcomputation = true;
    }

    if (MAX_CHUNK_SIZE != 0 && chunksize > MAX_CHUNK_SIZE)
    {
      chunksize = MAX_CHUNK_SIZE;
      deferhashcomputation = false;
    }
  }

  return true;
}


// Open all of the source files, compute the Hashes and CRC values, and store
// the results in the file verification and file description packets.
bool Par2Creator::OpenSourceFiles(const std::vector<std::string> &extrafiles, std::string basepath)
{
  std::atomic<bool> openfailed(false);

  //Total size of files for mt-progress line
  u64 mttotalsize = 0;
  u64 max_file_size = 0;
  std::vector<std::pair<u64, std::string>> sizedfiles;
  sizedfiles.reserve(extrafiles.size());
  for (size_t i=0; i<extrafiles.size(); ++i)
  {
    u64 sz = DiskFile::GetFileSize(extrafiles[i]);
    mttotalsize += sz;
    if (sz > max_file_size)
      max_file_size = sz;
    sizedfiles.emplace_back(sz, extrafiles[i]);
  }

  u32 open_filethreads = Par2Creator::GetFileThreads();
  if (auto_filethreads)
  {
    if (iomode == ioSequential)
    {
      if (mttotalsize >= 32ULL * 1024 * 1024 || max_file_size >= 16ULL * 1024 * 1024)
      {
        const u32 seq_cap = deferhashcomputation ? 2 : 1;
        open_filethreads = std::min<u32>(open_filethreads, seq_cap);
      }
    }
    else if (iomode == ioAuto &&
             (mttotalsize >= 2048ULL * 1024 * 1024 || max_file_size >= 512ULL * 1024 * 1024))
    {
      open_filethreads = std::min<u32>(open_filethreads, deferhashcomputation ? 6 : 4);
    }
  }

  const u64 sort_threshold = std::max<u64>(blocksize, 16ULL * 1024 * 1024);
  if (!deferhashcomputation && iomode != ioSequential && open_filethreads > 1 && sizedfiles.size() > 1)
  {
    std::stable_sort(sizedfiles.begin(), sizedfiles.end(),
      [sort_threshold](const std::pair<u64, std::string>& a, const std::pair<u64, std::string>& b) {
        const bool a_big = a.first >= sort_threshold;
        const bool b_big = b.first >= sort_threshold;
        if (a_big != b_big)
          return a_big;
        return a_big && (a.first > b.first);
      });
  }

  MTProgressMeter<u64> progress(sout, "", mttotalsize, output_lock);

  std::mutex packet_lock;
  std::atomic<u32> open_large_helpers(0);
  const u32 max_open_helpers = !enableprefetch ? 0
    : ((iomode == ioSequential) ? 1 : 4);

  auto open_single_file = [&, this](const std::pair<u64, std::string>& entry) {
    if (openfailed.load(std::memory_order_relaxed)) return;
    const u64 filesz = entry.first;
    const std::string& extrafile = entry.second;
    Par2CreatorSourceFile *sourcefile = new Par2CreatorSourceFile;

    std::string name;
    DiskFile::SplitRelativeFilename(extrafile, basepath, name);
    if (noiselevel > nlSilent)
    {
      std::lock_guard<std::mutex> lock(output_lock);
      sout << "Opening: " << name << std::endl;
    }

    struct OpenHelperBudgetGuard {
      std::atomic<u32> &counter;
      bool acquired = false;
      OpenHelperBudgetGuard(std::atomic<u32> &c, u32 limit, bool want) : counter(c) {
        if (want) {
          u32 cur = counter.load(std::memory_order_relaxed);
          while (cur < limit && !counter.compare_exchange_weak(cur, cur + 1, std::memory_order_acq_rel))
          {}
          acquired = (cur < limit);
        }
      }
      ~OpenHelperBudgetGuard() {
        if (acquired) counter.fetch_sub(1, std::memory_order_release);
      }
    };
    const bool want_open_helper =
      enableprefetch &&
      !deferhashcomputation &&
      (iomode != ioSequential || open_filethreads == 1) &&
      effective_nthreads >= 2 &&
      filesz >= 32ULL * 1024 * 1024;
    OpenHelperBudgetGuard open_helper_guard(open_large_helpers, max_open_helpers, want_open_helper);

    // Open the source file and compute its Hashes and CRCs.
    if (!sourcefile->Open(noiselevel, sout, serr, extrafile, blocksize, deferhashcomputation, basepath, progress, output_lock, open_helper_guard.acquired))
    {
      delete sourcefile;
      openfailed.store(true, std::memory_order_relaxed);
      return;
    }

    // Record the file verification and file description packets
    // in the critical packet list.
    {
      std::lock_guard<std::mutex> lock(packet_lock);
      sourcefile->RecordCriticalPackets(criticalpackets);

      // Add the source file to the sourcefiles array.
      sourcefiles.push_back(sourcefile);
    }
    // Close the source file until its needed
    sourcefile->Close();
  };

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
  std::vector<std::pair<u64, std::string>> regularfiles;
  std::vector<std::pair<u64, std::string>> smallfiles;
  if (!deferhashcomputation && blocksize >= 64 * 1024)
  {
    regularfiles.reserve(sizedfiles.size());
    for (const auto &entry : sizedfiles)
    {
      if (entry.first > 0 && entry.first <= blocksize)
        smallfiles.push_back(entry);
      else
        regularfiles.push_back(entry);
    }
  }

  if (smallfiles.size() >= 4)
  {
    struct OpenWorkItem {
      bool is_batch;
      std::pair<u64, std::string> single;
      std::vector<std::pair<u64, std::string>> batch;
    };
    std::vector<OpenWorkItem> workitems;
    workitems.reserve(regularfiles.size() + (smallfiles.size() + 31) / 32);

    for (auto &entry : regularfiles)
    {
      OpenWorkItem item;
      item.is_batch = false;
      item.single = std::move(entry);
      workitems.push_back(std::move(item));
    }
    const size_t kSmallBatchSize = 32;
    for (size_t i = 0; i < smallfiles.size(); i += kSmallBatchSize)
    {
      OpenWorkItem item;
      item.is_batch = true;
      size_t end = std::min(smallfiles.size(), i + kSmallBatchSize);
      item.batch.assign(smallfiles.begin() + i, smallfiles.begin() + end);
      workitems.push_back(std::move(item));
    }

    foreach_parallel<OpenWorkItem>(workitems, open_filethreads, [&, this](const OpenWorkItem &item) {
      if (openfailed.load(std::memory_order_relaxed)) return;
      if (!item.is_batch)
      {
        open_single_file(item.single);
        return;
      }

      struct OpenSmallLane {
        std::string extrafile;
        u64 filesize;
        DiskFile *diskfile;
        MD5Single file_md5;
        MD5Hash hash16k;
        u32 crc;
      };
      std::vector<OpenSmallLane> lanes;
      lanes.reserve(item.batch.size());
      u64 total_lane_bytes = 0;
      u64 max_lane_filesize = 0;

      for (const auto &entry : item.batch)
      {
        std::string name;
        DiskFile::SplitRelativeFilename(entry.second, basepath, name);
        if (noiselevel > nlSilent)
        {
          std::lock_guard<std::mutex> lock(output_lock);
          sout << "Opening: " << name << std::endl;
        }
        DiskFile *df = new DiskFile(sout, serr, output_lock);
        if (!df->Open(entry.second, entry.first))
        {
          delete df;
          for (auto &l : lanes)
          {
            l.diskfile->Close();
            delete l.diskfile;
          }
          openfailed.store(true, std::memory_order_relaxed);
          return;
        }
        OpenSmallLane lane;
        lane.extrafile = entry.second;
        lane.filesize = entry.first;
        lane.diskfile = df;
        lane.crc = 0;
        total_lane_bytes += entry.first;
        if (entry.first > max_lane_filesize)
          max_lane_filesize = entry.first;
        lanes.push_back(std::move(lane));
      }

      const size_t kSliceSize = 65536;
      alignas(64) static const unsigned char zero_slice[kSliceSize] = {};
      std::vector<const void*> ptrs(lanes.size(), zero_slice);
      MD5Multi md5multi((int)lanes.size());
      bool batch_ok = true;

      if (total_lane_bytes <= 32ULL * 1024 * 1024)
      {
        std::unique_ptr<char[]> batch_buf(new char[(size_t)std::max<u64>(1, total_lane_bytes)]);
        std::vector<u64> lane_offsets(lanes.size(), 0);
        u64 write_off = 0;

        for (size_t i = 0; i < lanes.size(); ++i)
        {
          OpenSmallLane &lane = lanes[i];
          lane_offsets[i] = write_off;
          char *dst = batch_buf.get() + write_off;
          if (!lane.diskfile->Read(0, dst, (size_t)lane.filesize))
          {
            batch_ok = false;
            lane.diskfile->Close();
            break;
          }
          lane.file_md5.update(dst, (size_t)lane.filesize);
          if (lane.filesize >= 16384)
          {
            MD5Single ctx16k;
            ctx16k.update(dst, 16384);
            ctx16k.end(lane.hash16k.hash);
          }
          lane.crc = CRC32_Calc(dst, (size_t)lane.filesize);
          lane.diskfile->Close();
          write_off += lane.filesize;
        }

        if (batch_ok)
        {
          std::unique_ptr<char[]> tail_buf(new char[lanes.size() * kSliceSize]);
          u64 offset = 0;
          for (; offset < max_lane_filesize; offset += kSliceSize)
          {
            size_t step = (size_t)std::min<u64>(kSliceSize, blocksize - offset);
            for (size_t i = 0; i < lanes.size(); ++i)
            {
              const OpenSmallLane &lane = lanes[i];
              if (offset >= lane.filesize)
              {
                ptrs[i] = zero_slice;
                continue;
              }
              const u64 rem = lane.filesize - offset;
              if (rem >= step)
              {
                ptrs[i] = batch_buf.get() + lane_offsets[i] + offset;
              }
              else
              {
                char *tdst = &tail_buf[i * kSliceSize];
                memcpy(tdst, batch_buf.get() + lane_offsets[i] + offset, (size_t)rem);
                memset(tdst + (size_t)rem, 0, step - (size_t)rem);
                ptrs[i] = tdst;
              }
            }
            md5multi.update(ptrs.data(), step);
          }
          if (offset < blocksize)
          {
            for (size_t i = 0; i < lanes.size(); ++i)
              ptrs[i] = zero_slice;
            for (; offset < blocksize; offset += kSliceSize)
            {
              size_t step = (size_t)std::min<u64>(kSliceSize, blocksize - offset);
              md5multi.update(ptrs.data(), step);
            }
          }
        }
      }
      else
      {
        std::unique_ptr<char[]> slice_buf(new char[lanes.size() * kSliceSize]);
        u64 offset = 0;
        for (; offset < max_lane_filesize && batch_ok; offset += kSliceSize)
        {
          size_t step = (size_t)std::min<u64>(kSliceSize, blocksize - offset);
          for (size_t i = 0; i < lanes.size(); ++i)
          {
            OpenSmallLane &lane = lanes[i];
            if (offset >= lane.filesize)
            {
              ptrs[i] = zero_slice;
              continue;
            }
            size_t to_read = (size_t)std::min<u64>(step, lane.filesize - offset);
            char *dst = &slice_buf[i * kSliceSize];
            if (!lane.diskfile->Read(offset, dst, to_read))
            {
              batch_ok = false;
              break;
            }
            lane.file_md5.update(dst, to_read);
            if (offset == 0 && lane.filesize >= 16384)
            {
              MD5Single ctx16k;
              ctx16k.update(dst, 16384);
              ctx16k.end(lane.hash16k.hash);
            }
            lane.crc = CRCUpdateBlock(lane.crc, to_read) ^ CRC32_Calc(dst, to_read);
            if (offset + to_read >= lane.filesize)
              lane.diskfile->Close();
            if (to_read < step)
              memset(dst + to_read, 0, step - to_read);
            ptrs[i] = dst;
          }
          if (batch_ok)
            md5multi.update(ptrs.data(), step);
        }
        if (batch_ok && offset < blocksize)
        {
          for (size_t i = 0; i < lanes.size(); ++i)
            ptrs[i] = zero_slice;
          for (; offset < blocksize; offset += kSliceSize)
          {
            size_t step = (size_t)std::min<u64>(kSliceSize, blocksize - offset);
            md5multi.update(ptrs.data(), step);
          }
        }
      }

      if (!batch_ok)
      {
        for (auto &l : lanes)
        {
          l.diskfile->Close();
          delete l.diskfile;
        }
        openfailed.store(true, std::memory_order_relaxed);
        return;
      }

      md5multi.end();
      std::vector<Par2CreatorSourceFile*> built;
      built.reserve(lanes.size());
      for (size_t i = 0; i < lanes.size(); ++i)
      {
        OpenSmallLane &lane = lanes[i];
        lane.diskfile->Close();
        MD5Hash filehash;
        lane.file_md5.end(filehash.hash);
        MD5Hash hash16k = (lane.filesize < 16384) ? filehash : lane.hash16k;
        u32 blockcrc = lane.crc;
        if (lane.filesize < blocksize)
          blockcrc = ~CRCUpdateBlock(~blockcrc, blocksize - lane.filesize);
        MD5Hash blockhash;
        md5multi.get1((unsigned)i, blockhash.hash);

        Par2CreatorSourceFile *sf = new Par2CreatorSourceFile;
        sf->InitPrecomputedSingleBlock(noiselevel, sout, serr, lane.extrafile, lane.filesize, basepath, lane.diskfile, filehash, hash16k, blockhash, blockcrc);
        built.push_back(sf);
      }

      if (noiselevel > nlQuiet)
        progress.Add(total_lane_bytes);

      {
        std::lock_guard<std::mutex> lock(packet_lock);
        for (Par2CreatorSourceFile *sf : built)
        {
          sf->RecordCriticalPackets(criticalpackets);
          sourcefiles.push_back(sf);
        }
      }
    });
  }
  else
#endif
  {
    foreach_parallel<std::pair<u64, std::string>>(sizedfiles, open_filethreads, open_single_file);
  }

  if (openfailed.load(std::memory_order_relaxed))
    return false;

  return true;
}

// Create the main packet and determine the setid to use with all packets
bool Par2Creator::CreateMainPacket(void)
{
  // Construct the main packet from the list of source files and the block size.
  mainpacket = new MainPacket;

  // Add the main packet to the list of critical packets.
  criticalpackets.push_back(mainpacket);

  // Create the packet (sourcefiles will get sorted into FileId order).
  return mainpacket->Create(sourcefiles, blocksize);
}

// Create the creator packet.
bool Par2Creator::CreateCreatorPacket(void)
{
  // Construct the creator packet
  creatorpacket = new CreatorPacket;

  // Create the packet
  return creatorpacket->Create(mainpacket->SetId());
}

// Initialise all of the source blocks ready to start reading data from the source files.
bool Par2Creator::CreateSourceBlocks(void)
{
  // Allocate the array of source blocks
  sourceblocks.resize(sourceblockcount);

  std::vector<DataBlock>::iterator sourceblock = sourceblocks.begin();

  for (std::vector<Par2CreatorSourceFile*>::iterator sourcefile = sourcefiles.begin();
       sourcefile!= sourcefiles.end();
       sourcefile++)
  {
    // Allocate the appropriate number of source blocks to each source file.
    // sourceblock will be advanced.

    (*sourcefile)->InitialiseSourceBlocks(sourceblock, blocksize);
  }

  return true;
}

class FileAllocation
{
public:
  FileAllocation(void)
  : filename("")
  {
    exponent = 0;
    count = 0;
  }

  std::string filename;
  u32 exponent;
  u32 count;
};

// Create all of the output files and allocate all packets to appropriate file offsets.
bool Par2Creator::InitialiseOutputFiles(const std::string &parfilename)
{
  // Allocate the recovery packets
  recoverypackets.resize(recoveryblockcount);

  // Choose filenames and decide which recovery blocks to place in each file
  std::vector<FileAllocation> fileallocations;
  fileallocations.resize(recoveryfilecount+1); // One extra file with no recovery blocks
  {
    // Decide how many recovery blocks to place in each file
    u32 exponent = firstrecoveryblock;
    if (recoveryfilecount > 0)
    {
      switch (recoveryfilescheme)
      {
      case scUnknown:
        {
          assert(false);
          return false;
        }
        break;
      case scUniform:
        {
          // Files will have roughly the same number of recovery blocks each.

          u32 base      = recoveryblockcount / recoveryfilecount;
          u32 remainder = recoveryblockcount % recoveryfilecount;

          for (u32 filenumber=0; filenumber<recoveryfilecount; filenumber++)
          {
            fileallocations[filenumber].exponent = exponent;
            fileallocations[filenumber].count = (filenumber<remainder) ? base+1 : base;
            exponent += fileallocations[filenumber].count;
          }
        }
        break;

      case scVariable:
        {
          // Files will have recovery blocks allocated in an exponential fashion.

          // Work out how many blocks to place in the smallest file
          u32 lowblockcount = 1;
          u32 maxrecoveryblocks = (1 << recoveryfilecount) - 1;
          while (maxrecoveryblocks < recoveryblockcount)
          {
            lowblockcount <<= 1;
            maxrecoveryblocks <<= 1;
          }

          // Allocate the blocks.
          u32 blocks = recoveryblockcount;
          for (u32 filenumber=0; filenumber<recoveryfilecount; filenumber++)
          {
            u32 number = std::min(lowblockcount, blocks);
            fileallocations[filenumber].exponent = exponent;
            fileallocations[filenumber].count = number;
            exponent += number;
            blocks -= number;
            lowblockcount <<= 1;
          }
        }
        break;

      case scLimited:
        {
          // Files will be allocated in an exponential fashion but the
          // Maximum file size will be limited.

          u32 largest = (u32)((largestfilesize + blocksize-1) / blocksize);
          u32 filenumber = recoveryfilecount;
          u32 blocks = recoveryblockcount;

          exponent = firstrecoveryblock + recoveryblockcount;

          // Allocate uniformly at the top
          while (blocks >= 2*largest && filenumber > 0)
          {
            filenumber--;
            exponent -= largest;
            blocks -= largest;

            fileallocations[filenumber].exponent = exponent;
            fileallocations[filenumber].count = largest;
          }
          assert(blocks > 0 && filenumber > 0);

          exponent = firstrecoveryblock;
          u32 count = 1;
          u32 files = filenumber;

          // Allocate exponentially at the bottom
          for (filenumber=0; filenumber<files; filenumber++)
          {
            u32 number = std::min(count, blocks);
            fileallocations[filenumber].exponent = exponent;
            fileallocations[filenumber].count = number;

            exponent += number;
            blocks -= number;
            count <<= 1;
          }
        }
        break;
      }
    }

     // There will be an extra file with no recovery blocks.
    fileallocations[recoveryfilecount].exponent = exponent;
    fileallocations[recoveryfilecount].count = 0;

    // Determine digit widths for recovery filenames
    u32 digitsLow = 1, digitsCount = 1;
    {
      u32 limitLow = 0;
      u32 limitCount = 0;
      for (u32 filenumber=0; filenumber<=recoveryfilecount; filenumber++)
      {
        if (limitLow < fileallocations[filenumber].exponent)
        {
          limitLow = fileallocations[filenumber].exponent;
        }
        if (limitCount < fileallocations[filenumber].count)
        {
          limitCount = fileallocations[filenumber].count;
        }
      }

      for (u32 t=limitLow; t>=10; t/=10)
      {
        digitsLow++;
      }

      for (u32 t=limitCount; t>=10; t/=10)
      {
        digitsCount++;
      }
    }

    // Set the filenames
    for (u32 filenumber=0; filenumber<recoveryfilecount; filenumber++)
    {
      std::ostringstream filename;
      filename << parfilename
               << ".vol" << std::setw(digitsLow) << std::setfill('0') << fileallocations[filenumber].exponent
               << "+" << std::setw(digitsCount) << std::setfill('0') << fileallocations[filenumber].count
               << ".par2";

      if (filename.str().length() > _MAX_PATH)
      {
        serr << filename.str() << " pathlength is more than " << _MAX_PATH << "." << std::endl;
        return false;
      }
      fileallocations[filenumber].filename = filename.str();
    }

    std::string mainpar = parfilename + ".par2";
    if (mainpar.length() > _MAX_PATH)
    {
      serr << mainpar << " pathlength is more than " << _MAX_PATH << "." << std::endl;
      return false;
    }
    fileallocations[recoveryfilecount].filename = mainpar;
  }

  // Allocate the recovery files
  {
    recoveryfiles.resize(recoveryfilecount+1, DiskFile(sout, serr, output_lock)); // pass default constructor.

    // Sort critical packets, so we get consistency.
    criticalpackets.sort(CriticalPacket::CompareLess);

    // Allocate packets to the output files
    {
      const MD5Hash &setid = mainpacket->SetId();
      std::vector<RecoveryPacket>::iterator recoverypacket = recoverypackets.begin();

      std::vector<DiskFile>::iterator recoveryfile = recoveryfiles.begin();
      std::vector<FileAllocation>::iterator fileallocation = fileallocations.begin();

      // For each recovery file:
      while (recoveryfile != recoveryfiles.end())
      {
        // How many recovery blocks in this file
        u32 count = fileallocation->count;

        // start at the beginning of the recovery file
        u64 offset = 0;

        if (count == 0)
        {
          // Write one set of critical packets
          std::list<CriticalPacket*>::const_iterator nextCriticalPacket = criticalpackets.begin();

          while (nextCriticalPacket != criticalpackets.end())
          {
            criticalpacketentries.push_back(CriticalPacketEntry(&*recoveryfile,
                                                                offset,
                                                                *nextCriticalPacket));
            offset += (*nextCriticalPacket)->PacketLength();

            ++nextCriticalPacket;
          }
        }
        else
        {
          // How many copies of each critical packet
          u32 copies = 0;
          for (u32 t=count; t>0; t>>=1)
          {
            copies++;
          }

          // Get ready to iterate through the critical packets
          u64 packetCount = 0;
          std::list<CriticalPacket*>::const_iterator nextCriticalPacket = criticalpackets.end();

          // What is the first exponent
          u32 exponent = fileallocation->exponent;

          // Start allocating the recovery packets
          u32 limit = exponent + count;
          while (exponent < limit)
          {
            // Add the next recovery packet
            recoverypacket->Create(&*recoveryfile, offset, blocksize, exponent, setid);

            offset += recoverypacket->PacketLength();
            ++recoverypacket;
            ++exponent;

            // Add some critical packets
            packetCount += copies * criticalpackets.size();
            while (packetCount >= count)
            {
              if (nextCriticalPacket == criticalpackets.end()) nextCriticalPacket = criticalpackets.begin();
              criticalpacketentries.push_back(CriticalPacketEntry(&*recoveryfile,
                                                                  offset,
                                                                  *nextCriticalPacket));
              offset += (*nextCriticalPacket)->PacketLength();
              ++nextCriticalPacket;

              packetCount -= count;
            }
          }
        }

        // Add one copy of the creator packet
        criticalpacketentries.push_back(CriticalPacketEntry(&*recoveryfile,
                                                            offset,
                                                            creatorpacket));
        offset += creatorpacket->PacketLength();

        // Create the file on disk and make it the required size
        if (!recoveryfile->Create(fileallocation->filename, offset))
          return false;

        ++recoveryfile;
        ++fileallocation;
      }
    }
  }

  return true;
}

// Allocate memory buffers for reading and writing data to disk.
bool Par2Creator::AllocateBuffers(void)
{
  // Add up to 192 bytes per slot (+64B base alignment) so single-pass recovery
  // output can reuse transferbuffer directly for contiguous header+data slots
  // without allocating a separate staging buffer.
  const size_t slot_stride = (128 + chunksize + 63) & ~size_t(63);
  transferbuffer_bytes = slot_stride * transfer_buffers + 64;
  transferbuffer = new u8[transferbuffer_bytes];

  if (transferbuffer == NULL)
  {
    transferbuffer_bytes = 0;
    serr << "Could not allocate buffer memory." << std::endl;
    return false;
  }

  return true;
}

// Read source data, process it through the RS matrix and write it to disk.
bool Par2Creator::ProcessData(u64 blockoffset, size_t blocklength, ProgressMeter<u64> &progress)
{
  // If we have deferred computation of the file hash and block crc and hashes
  // sourcefile and sourceindex will be used to update them during
  // the main recovery block computation
  std::vector<Par2CreatorSourceFile*>::iterator sourcefile = sourcefiles.begin();
  u32 sourceindex = 0;

  std::vector<DataBlock>::iterator sourceblock;
  u32 inputblock;

  DiskFile *lastopenfile = NULL;

  // Zero-copy transfer-buffer hashing for large single-pass blocks (>= 4 MiB)
  // or single-file single-pass sets (>= 64 KiB): hashes each input block
  // directly from transferbuffer on background worker(s) overlapped with
  // sequential prefetch and ParPar GF16 compute, eliminating a second read of
  // the entire dataset from the OS page cache / disk.
  const bool use_direct_transfer_hash =
    deferhashcomputation &&
    blockoffset == 0 &&
    blocklength == blocksize &&
    effective_nthreads > 1 &&
    sourceblockcount >= 4 &&
    (blocklength >= 4 * 1024 * 1024 ||
     (sourcefiles.size() == 1 && blocklength >= 65536));

  // Decouple deferred source-file hashing from the GF16 submission loop for
  // multi-file small-block sets where parallel file hashing across many cores
  // outperforms the NUM_TRANSFER_BUFFERS window.
  const bool use_async_hash = !use_direct_transfer_hash &&
                              deferhashcomputation &&
                              blockoffset == 0 &&
                              blocklength == blocksize &&
                              effective_nthreads > 1 &&
                              sourceblockcount >= 8 &&
                              blocklength >= 4096;

  struct AsyncHashCoordinator {
    std::mutex mu;
    std::condition_variable cv;
    std::vector<u64> bytes_read;
    std::atomic<u64> total_bytes_read{0};
    std::atomic<u64> bytes_hashed_total{0};
    std::atomic<u32> active_large_helpers{0};
    std::atomic<bool> waiting_for_hash_lag{false};
    bool all_read_done = false;
    bool aborted = false;
    std::atomic<bool> failed{false};
    std::atomic<size_t> next_file{0};
    std::vector<std::thread> workers;
    bool joined = false;

    void abort_and_join() {
      if (joined) return;
      {
        std::lock_guard<std::mutex> lk(mu);
        aborted = true;
      }
      cv.notify_all();
      for (auto &w : workers) {
        if (w.joinable()) w.join();
      }
      joined = true;
    }

    void finish_and_join() {
      if (joined) return;
      {
        std::lock_guard<std::mutex> lk(mu);
        all_read_done = true;
      }
      cv.notify_all();
      for (auto &w : workers) {
        if (w.joinable()) w.join();
      }
      joined = true;
    }

    ~AsyncHashCoordinator() {
      abort_and_join();
    }
  } async_hash;

  if (use_async_hash)
  {
    async_hash.bytes_read.assign(sourcefiles.size(), 0);
    const u32 hash_workers = std::min<u32>(effective_nthreads, (u32)sourcefiles.size());
    const bool allow_helper = (sourcefiles.size() == 1 && effective_nthreads >= 3);

    async_hash.workers.reserve(hash_workers);
    for (u32 w = 0; w < hash_workers; ++w)
    {
      async_hash.workers.emplace_back([&, allow_helper]() {
        for (;;)
        {
          size_t idx = async_hash.next_file.fetch_add(1, std::memory_order_relaxed);
          if (idx >= sourcefiles.size())
            break;
          if (async_hash.failed.load(std::memory_order_relaxed))
            break;

          Par2CreatorSourceFile *sf = sourcefiles[idx];
          auto wait_for_bytes = [&async_hash, idx](u64 needed) -> bool {
            std::unique_lock<std::mutex> lk(async_hash.mu);
            async_hash.cv.wait(lk, [&]() {
              return async_hash.aborted ||
                     async_hash.all_read_done ||
                     async_hash.bytes_read[idx] >= needed;
            });
            return !async_hash.aborted;
          };

          struct LargeHashHelperGuard {
            std::atomic<u32> &counter;
            bool acquired = false;
            LargeHashHelperGuard(std::atomic<u32> &c, u32 limit, bool want) : counter(c) {
              if (want) {
                u32 cur = counter.load(std::memory_order_relaxed);
                while (cur < limit && !counter.compare_exchange_weak(cur, cur + 1, std::memory_order_acq_rel))
                {}
                acquired = (cur < limit);
              }
            }
            ~LargeHashHelperGuard() {
              if (acquired) counter.fetch_sub(1, std::memory_order_release);
            }
          };

          const u32 max_hash_helpers = (iomode == ioSequential) ? 1 : 4;
          const bool want_file_helper =
            enableprefetch &&
            (allow_helper ||
             (effective_nthreads >= 2 && sf->FileSize() >= 32ULL * 1024 * 1024));
          LargeHashHelperGuard helper_guard(async_hash.active_large_helpers, max_hash_helpers, want_file_helper && !allow_helper);
          const bool file_allow_helper = enableprefetch && (allow_helper || helper_guard.acquired);

          auto on_bytes_hashed = [&async_hash](u64 n) {
            async_hash.bytes_hashed_total.fetch_add(n, std::memory_order_seq_cst);
            if (async_hash.waiting_for_hash_lag.load(std::memory_order_seq_cst))
            {
              std::lock_guard<std::mutex> lk(async_hash.mu);
              async_hash.cv.notify_all();
            }
          };

          if (!sf->ComputeDeferredHashes(blocksize, sout, serr, output_lock, file_allow_helper, wait_for_bytes, on_bytes_hashed))
          {
            {
              std::lock_guard<std::mutex> lk(async_hash.mu);
              async_hash.failed.store(true, std::memory_order_release);
            }
            async_hash.cv.notify_all();
            break;
          }
        }
      });
    }
  }

  // Advance past any empty files so sourcefile/cur_file_idx track sourceblocks
  size_t cur_file_idx = 0;
  u64 cur_file_bytes = 0;
  u64 running_bytes_read = 0;
  while (sourcefile != sourcefiles.end() && (*sourcefile)->BlockCount() == 0)
  {
    ++sourcefile;
    ++cur_file_idx;
  }

  // For tracking input buffer availability
  std::future<void> bufferavail[NUM_TRANSFER_BUFFERS];
  const u32 ring_size = transfer_buffers;
  u32 bufferindex = ring_size - 1;
  // Set active input buffers to available
  for (u32 i = 0; i < ring_size; i++)
  {
    std::promise<void> stub;
    bufferavail[i] = stub.get_future();
    stub.set_value();
  }

  // Clear existing output data in backend
  parpar.discardOutput();

  // In multi-pass mode past offset 0, skip blocks whose valid data ended in
  // an earlier pass (all-zero slices contribute 0 * coeff = 0 to RS outputs).
  std::vector<u32> active_indices;
  const bool filter_nonzero_slices = (!deferhashcomputation && blockoffset > 0);
  if (filter_nonzero_slices)
  {
    active_indices.reserve(sourceblockcount);
    for (u32 idx = 0; idx < sourceblockcount; ++idx)
    {
      if (sourceblocks[idx].GetLength() > blockoffset)
        active_indices.push_back(idx);
    }
    const u32 skipped = sourceblockcount - (u32)active_indices.size();
    if (noiselevel > nlQuiet && skipped > 0)
      progress.Add((u64)skipped * blocklength);
  }
  const u32 work_blockcount = filter_nonzero_slices ? (u32)active_indices.size() : sourceblockcount;

  // Overlap large sequential source-block reads (>= 2 MiB) with ParPar input
  // submission and GF16 compute across the existing NUM_TRANSFER_BUFFERS ring.
  const bool use_input_prefetch = enableprefetch &&
                                  (blocklength >= 2 * 1024 * 1024) &&
                                  (work_blockcount >= 4) &&
                                  (effective_nthreads >= 2);
  auto get_source_block = [this, filter_nonzero_slices, &active_indices](u32 k) -> DataBlock* {
    return &sourceblocks[filter_nonzero_slices ? active_indices[k] : k];
  };
  SequentialBlockPrefetch<decltype(get_source_block)> in_prefetch;
  if (use_input_prefetch)
  {
    in_prefetch.start(work_blockcount, ring_size, blockoffset, blocklength,
                      transferbuffer, chunksize, get_source_block);
  }

  struct DirectTransferHasher {
    struct Job {
      u32 slot;
      Par2CreatorSourceFile *sf;
      u32 blk_idx;
      bool is_last;
      const void *buf;
      size_t len;
    };
#if defined(PARPAR_ENABLE_HASHER_MULTIMD5) && defined(PARPAR_ENABLE_HASHER_MD5CRC)
    struct ZeroPadItem {
      Par2CreatorSourceFile *sf;
      u32 blk_idx;
      u32 crc;
      uint32_t state[4];
      u64 zero_blocks;
    };
#endif

    u64 blksize = 0;
    std::mutex mu;
    std::condition_variable cv;
    std::deque<Job> queue;
    std::vector<Par2CreatorSourceFile*> active_files;
    bool slot_busy[NUM_TRANSFER_BUFFERS] = {};
    bool done = false;
    bool aborted = false;
    bool joined = false;
    std::vector<std::thread> workers;

#if defined(PARPAR_ENABLE_HASHER_MULTIMD5) && defined(PARPAR_ENABLE_HASHER_MD5CRC)
    std::mutex zeropad_mu;
    std::vector<ZeroPadItem> pending_zeropad;

    void flush_zeropad_items(std::vector<ZeroPadItem> &items) {
      if (items.empty())
        return;

      std::sort(items.begin(), items.end(),
                [](const ZeroPadItem &a, const ZeroPadItem &b) {
                  return a.zero_blocks > b.zero_blocks;
                });

      const size_t cnt = items.size();
      const size_t kZeroChunkBlocks = 1024; // 64 KiB (1024 * 64B)
      alignas(64) static const unsigned char zero_chunk[kZeroChunkBlocks * 64] = {};
      std::vector<const void*> ptrs(cnt, zero_chunk);

      MD5Multi md5m((int)cnt);
      u64 remaining = items[0].zero_blocks;
      size_t next_inject = 0;

      while (remaining > 0)
      {
        while (next_inject < cnt && items[next_inject].zero_blocks == remaining)
        {
          md5m.setLaneState((unsigned)next_inject, items[next_inject].state);
          ++next_inject;
        }
        const u64 next_stop = (next_inject < cnt) ? items[next_inject].zero_blocks : 0;
        u64 to_run = remaining - next_stop;
        while (to_run > 0)
        {
          const u64 step_blocks = std::min<u64>(to_run, kZeroChunkBlocks);
          md5m.update(ptrs.data(), (size_t)(step_blocks * 64));
          to_run -= step_blocks;
        }
        remaining = next_stop;
      }
      while (next_inject < cnt)
      {
        md5m.setLaneState((unsigned)next_inject, items[next_inject].state);
        ++next_inject;
      }
      const size_t tail_zeros = (size_t)(blksize & 63);
      if (tail_zeros > 0)
        md5m.update(ptrs.data(), tail_zeros);
      md5m.endWithTotalLen(blksize);

      for (size_t i = 0; i < cnt; ++i)
      {
        MD5Hash blkhash;
        md5m.get1((unsigned)i, blkhash.hash);
        items[i].sf->SetBlockHashAndCRC(items[i].blk_idx, blkhash, items[i].crc);
      }
    }
#endif

    void start(u32 nworkers, u64 _blksize) {
      blksize = _blksize;
      workers.reserve(nworkers);
      for (u32 w = 0; w < nworkers; ++w) {
        workers.emplace_back([this]() {
          for (;;) {
            Job job;
            {
              std::unique_lock<std::mutex> lk(mu);
              auto pick_ready = [&]() -> std::deque<Job>::iterator {
                for (auto it = queue.begin(); it != queue.end(); ++it) {
                  if (std::find(active_files.begin(), active_files.end(), it->sf) == active_files.end())
                    return it;
                }
                return queue.end();
              };
              cv.wait(lk, [&]() {
                return aborted || (pick_ready() != queue.end()) || (done && queue.empty());
              });
              if (aborted || (done && queue.empty()))
                break;
              auto it = pick_ready();
              if (it == queue.end())
                continue;
              job = *it;
              queue.erase(it);
              active_files.push_back(job.sf);
            }

#if defined(PARPAR_ENABLE_HASHER_MULTIMD5) && defined(PARPAR_ENABLE_HASHER_MD5CRC)
            ZeroPadItem zitem;
            bool deferred_zeropad = false;
            if (job.is_last)
            {
              zitem.sf = job.sf;
              zitem.blk_idx = job.blk_idx;
              deferred_zeropad = job.sf->UpdateHashesDeferredZeroPad(
                job.blk_idx, job.buf, job.len, zitem.state, zitem.crc, zitem.zero_blocks);
              job.sf->FinishHashes();
            }
            else
            {
              job.sf->UpdateHashes(job.blk_idx, job.buf, job.len);
            }
#else
            job.sf->UpdateHashes(job.blk_idx, job.buf, job.len);
            if (job.is_last)
              job.sf->FinishHashes();
#endif

            {
              std::lock_guard<std::mutex> lk(mu);
              auto ait = std::find(active_files.begin(), active_files.end(), job.sf);
              if (ait != active_files.end())
                active_files.erase(ait);
              slot_busy[job.slot] = false;
            }
            cv.notify_all();

#if defined(PARPAR_ENABLE_HASHER_MULTIMD5) && defined(PARPAR_ENABLE_HASHER_MD5CRC)
            if (deferred_zeropad)
            {
              std::vector<ZeroPadItem> to_flush;
              {
                std::lock_guard<std::mutex> zlk(zeropad_mu);
                pending_zeropad.push_back(zitem);
                if (pending_zeropad.size() >= 32)
                  to_flush.swap(pending_zeropad);
              }
              if (!to_flush.empty())
                flush_zeropad_items(to_flush);
            }
#endif
          }
        });
      }
    }

    void submit(u32 slot, Par2CreatorSourceFile *sf, u32 blk_idx, bool is_last, const void *buf, size_t len) {
      {
        std::lock_guard<std::mutex> lk(mu);
        slot_busy[slot] = true;
        queue.push_back({slot, sf, blk_idx, is_last, buf, len});
      }
      cv.notify_one();
    }

    void wait_slot(u32 slot) {
      std::unique_lock<std::mutex> lk(mu);
      cv.wait(lk, [&]() { return !slot_busy[slot] || aborted; });
    }

    void finish_and_join() {
      if (joined) return;
      {
        std::lock_guard<std::mutex> lk(mu);
        done = true;
      }
      cv.notify_all();
      for (auto &w : workers) {
        if (w.joinable()) w.join();
      }
#if defined(PARPAR_ENABLE_HASHER_MULTIMD5) && defined(PARPAR_ENABLE_HASHER_MD5CRC)
      if (!aborted && !pending_zeropad.empty())
      {
        std::vector<ZeroPadItem> rem;
        rem.swap(pending_zeropad);
        flush_zeropad_items(rem);
      }
#endif
      joined = true;
    }

    void abort_and_join() {
      if (joined) return;
      {
        std::lock_guard<std::mutex> lk(mu);
        aborted = true;
      }
      cv.notify_all();
      for (auto &w : workers) {
        if (w.joinable()) w.join();
      }
      joined = true;
    }

    ~DirectTransferHasher() {
      abort_and_join();
    }
  } direct_hasher;

  if (use_direct_transfer_hash)
  {
    const u32 dworkers = (sourcefiles.size() <= 1) ? 1 : std::min<u32>(2, effective_nthreads);
    direct_hasher.start(dworkers, blocksize);
  }

  bool submitted_any = false;

  // For each active input block
  for (u32 k = 0; k < work_blockcount; ++k)
  {
    inputblock = filter_nonzero_slices ? active_indices[k] : k;
    sourceblock = sourceblocks.begin() + inputblock;

    void *inputbuffer = NULL;
    size_t read_len = 0;
    if (use_input_prefetch)
    {
      if (!in_prefetch.wait_ready(k))
        return false;
      bufferindex = k % ring_size;
      inputbuffer = (char*)transferbuffer + chunksize * bufferindex;
      read_len = in_prefetch.slot_len(k);
    }
    else
    {
      // Wait for next input buffer to become available
      bufferindex = (bufferindex + 1) % ring_size;
      inputbuffer = (char*)transferbuffer + chunksize * bufferindex;
      if (bufferavail[bufferindex].valid())
        bufferavail[bufferindex].get();
      if (use_direct_transfer_hash)
        direct_hasher.wait_slot(bufferindex);

      if (sourceblock->GetLength() > blockoffset)
      {
        // Are we reading from a new file?
        if (lastopenfile != (*sourceblock).GetDiskFile())
        {
          // Close the last file
          if (lastopenfile != NULL)
          {
            lastopenfile->Close();
          }

          // Open the new file
          lastopenfile = (*sourceblock).GetDiskFile();
          if (!lastopenfile->Open())
          {
            return false;
          }
        }

        // Read valid bytes without zero-padding the tail; ParPar zero-pads on prepare.
        if (!sourceblock->ReadDataNoPad(blockoffset, blocklength, inputbuffer, read_len))
          return false;
      }
    }

    if (read_len > 0)
    {
      // Wait for ParPar backend to be ready, if busy
      parpar.waitForAdd();
      // Send only valid bytes; ParPar zero-pads the rest in staging.
      bufferavail[bufferindex] = parpar.addInput(inputbuffer, read_len, inputblock);
      submitted_any = true;
    }

    if (use_direct_transfer_hash)
    {
      assert(blockoffset == 0 && blocklength == blocksize);
      assert(sourcefile != sourcefiles.end());
      const bool file_finished = (sourceindex + 1 >= (*sourcefile)->BlockCount());
      direct_hasher.submit(bufferindex, *sourcefile, sourceindex, file_finished, inputbuffer, blocklength);
    }
    else if (use_async_hash)
    {
      u64 blk_bytes = sourceblock->GetLength();
      cur_file_bytes += blk_bytes;
      running_bytes_read += blk_bytes;
      async_hash.total_bytes_read.store(running_bytes_read, std::memory_order_release);

      const bool file_finished = (sourceindex + 1 >= (*sourcefile)->BlockCount());
      const u64 hashed_now = async_hash.bytes_hashed_total.load(std::memory_order_seq_cst);
      const bool need_lag_pace = (running_bytes_read > hashed_now) &&
                                 (running_bytes_read - hashed_now > (512ULL * 1024 * 1024));
      if (file_finished || ((sourceindex + 1) & 15) == 0 || blocklength >= 1024 * 1024 || need_lag_pace)
      {
        {
          std::lock_guard<std::mutex> lk(async_hash.mu);
          async_hash.bytes_read[cur_file_idx] = cur_file_bytes;
        }
        async_hash.cv.notify_all();
      }
      if (need_lag_pace)
      {
        std::unique_lock<std::mutex> lk(async_hash.mu);
        async_hash.waiting_for_hash_lag.store(true, std::memory_order_seq_cst);
        async_hash.cv.wait(lk, [&]() {
          if (async_hash.failed.load(std::memory_order_acquire) || async_hash.aborted)
            return true;
          u64 h = async_hash.bytes_hashed_total.load(std::memory_order_seq_cst);
          return running_bytes_read <= h || (running_bytes_read - h <= (256ULL * 1024 * 1024));
        });
        async_hash.waiting_for_hash_lag.store(false, std::memory_order_seq_cst);
        if (async_hash.failed.load(std::memory_order_acquire))
          return false;
      }
    }
    else if (deferhashcomputation)
    {
      assert(blockoffset == 0 && blocklength == blocksize);
      assert(sourcefile != sourcefiles.end());

      (*sourcefile)->UpdateHashes(sourceindex, inputbuffer, blocklength);
    }

    if (noiselevel > nlQuiet)
      progress.Add(blocklength);

    if (use_input_prefetch && k >= (u32)(ring_size - 2))
    {
      const u32 retire_k = k - (u32)(ring_size - 2);
      const u32 retire_slot = retire_k % ring_size;
      if (bufferavail[retire_slot].valid())
        bufferavail[retire_slot].get();
      if (use_direct_transfer_hash)
        direct_hasher.wait_slot(retire_slot);
      in_prefetch.mark_retired(retire_k + 1);
    }

    if (!filter_nonzero_slices)
    {
      // Work out which source file the next block belongs to
      if (++sourceindex >= (*sourcefile)->BlockCount())
      {
        sourceindex = 0;
        cur_file_bytes = 0;
        ++sourcefile;
        ++cur_file_idx;
        while (sourcefile != sourcefiles.end() && (*sourcefile)->BlockCount() == 0)
        {
          ++sourcefile;
          ++cur_file_idx;
        }
      }
    }
  }

  if (!submitted_any)
  {
    // Ensure ParPar initializes output buffers and checksums to zero even when
    // every block in this pass was past the end of its source file.
    u32 zero_word = 0;
    parpar.waitForAdd();
    parpar.addInput(&zero_word, std::min<size_t>(blocklength, sizeof(zero_word)), static_cast<uint16_t>(0)).get();
  }

  if (use_async_hash)
  {
    {
      std::lock_guard<std::mutex> lk(async_hash.mu);
      async_hash.all_read_done = true;
    }
    async_hash.cv.notify_all();
  }

  // Flush backend
  parpar.endInput().get();

  // Wait for any remaining direct transfer-buffer hash jobs before recovery
  // output reuses transferbuffer.
  if (use_direct_transfer_hash)
  {
    direct_hasher.finish_and_join();
  }

  // Close the last file
  if (lastopenfile != NULL)
  {
    lastopenfile->Close();
  }

  if (noiselevel > nlQuiet)
    sout << "Writing recovery packets\r";

  if (recoveryblockcount > 0)
  {
#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
    // In single-pass mode, batch recovery outputs, compute packet MD5s via SIMD
    // MD5Multi, and write header + payload contiguously in one write. Reuses
    // transferbuffer (idle after parpar.endInput()) whenever the batch fits.
    const bool use_small_batched_out = (blockoffset == 0 &&
                                        blocklength == blocksize &&
                                        recoveryblockcount >= 2 &&
                                        blocklength <= 4 * 1024 * 1024);
    const bool use_large_batched_out = (blockoffset == 0 &&
                                        blocklength == blocksize &&
                                        recoveryblockcount >= 2 &&
                                        blocklength > 4 * 1024 * 1024);
    if (use_small_batched_out || use_large_batched_out)
    {
      const size_t pkt_hdr_size = sizeof(RECOVERYBLOCKPACKET);
      const size_t data_offset = 128; // >= pkt_hdr_size (68), 64-byte aligned for AVX-512
      const size_t hdr_offset = data_offset - pkt_hdr_size; // 60; header+data contiguous
      const size_t slot_stride = (data_offset + blocklength + 63) & ~size_t(63);

      u8 *aligned_transfer = (u8*)(((uintptr_t)transferbuffer + 63) & ~uintptr_t(63));
      const size_t aligned_transfer_bytes =
        (transferbuffer_bytes > (size_t)(aligned_transfer - (u8*)transferbuffer))
          ? (transferbuffer_bytes - (size_t)(aligned_transfer - (u8*)transferbuffer))
          : 0;

      if (use_small_batched_out)
      {
        const u32 max_by_mem = std::max<u32>(2, (u32)((8 * 1024 * 1024) / slot_stride));
        const u32 out_batch = std::min<u32>(32, std::min<u32>(recoveryblockcount, max_by_mem));

        std::vector<u8> raw_stage;
        u8 *stage_base = aligned_transfer;
        if ((size_t)out_batch * slot_stride > aligned_transfer_bytes)
        {
          raw_stage.resize((size_t)out_batch * slot_stride + 64);
          stage_base = (u8*)(((uintptr_t)raw_stage.data() + 63) & ~uintptr_t(63));
        }

        std::vector<std::future<bool>> out_futs(out_batch);
        // Wait for all queued batch outputs before raw_stage unwinds on early exit.
        struct OutFutsGuard {
          std::vector<std::future<bool>> &futs;
          ~OutFutsGuard() {
            for (auto &f : futs) {
              if (f.valid()) {
                f.wait();
              }
            }
          }
        } out_futs_guard{out_futs};
        std::unique_ptr<MD5Multi> out_md5;
        u32 out_md5_lanes = 0;

        for (u32 start = 0; start < recoveryblockcount; start += out_batch)
        {
          const u32 cnt = std::min<u32>(out_batch, recoveryblockcount - start);

          for (u32 i = 0; i < cnt; ++i)
          {
            u8 *slot = stage_base + (size_t)i * slot_stride;
            out_futs[i] = parpar.getOutput(start + i, slot + data_offset);
          }

          const void *ptrs[32];
          for (u32 i = 0; i < cnt; ++i)
          {
            if (!out_futs[i].get())
            {
              serr << "Internal checksum failure in recovery packet " << recoverypackets[start + i].Exponent() << std::endl;
              return false;
            }
            u8 *slot = stage_base + (size_t)i * slot_stride;
            memcpy(slot + hdr_offset, &recoverypackets[start + i].Header(), pkt_hdr_size);
            ptrs[i] = slot + hdr_offset + offsetof(PACKET_HEADER, setid);
          }

          MD5Hash hashes[32];
          const size_t hash_len = pkt_hdr_size - offsetof(PACKET_HEADER, setid) + blocklength;
          if (cnt >= 2)
          {
            if (!out_md5 || out_md5_lanes != cnt)
            {
              out_md5.reset(new MD5Multi((int)cnt));
              out_md5_lanes = cnt;
            }
            else
            {
              out_md5->reset();
            }
            out_md5->update(ptrs, hash_len);
            out_md5->end();
            out_md5->get(hashes);
          }
          else
          {
            MD5Single s;
            s.update(ptrs[0], hash_len);
            s.end(hashes[0].hash);
          }

          for (u32 i = 0; i < cnt; ++i)
          {
            u8 *slot = stage_base + (size_t)i * slot_stride;
            memcpy(slot + hdr_offset + offsetof(PACKET_HEADER, hash), &hashes[i], sizeof(MD5Hash));
            if (!recoverypackets[start + i].WritePacketWithHash(hashes[i], slot + hdr_offset, pkt_hdr_size + blocklength))
              return false;
          }
        }
      }
      else
      {
        // Large single-pass blocks (> 4 MiB): reuse transferbuffer's
        // transfer_buffers slots as two half-batches of contiguous
        // (header + data) slots, hashing via L1/L2-friendly 64 KiB streaming
        // MD5Multi while overlapping disk writes in writer_th.
        const u32 half_batch = std::max<u32>(1, transfer_buffers / 2);
        u8 *stage_base = aligned_transfer;

        std::future<bool> out_futs[NUM_TRANSFER_BUFFERS / 2];
        struct OutArrayGuard {
          std::future<bool> (&futs)[NUM_TRANSFER_BUFFERS / 2];
          ~OutArrayGuard() {
            for (size_t i = 0; i < NUM_TRANSFER_BUFFERS / 2; ++i) {
              if (futs[i].valid()) futs[i].wait();
            }
          }
        } out_futs_guard{out_futs};

        bool writer_ok = true;
        std::thread writer_th;
        struct WriterJoinGuard {
          std::thread &th;
          ~WriterJoinGuard() { if (th.joinable()) th.join(); }
        } writer_guard{writer_th};

        std::unique_ptr<MD5Multi> out_md5;
        u32 out_md5_lanes = 0;

        const size_t hash_len = pkt_hdr_size - offsetof(PACKET_HEADER, setid) + blocklength;
        const size_t kHashSlice = 65536;

        for (u32 start = 0; start < recoveryblockcount; start += half_batch)
        {
          const u32 cnt = std::min<u32>(half_batch, recoveryblockcount - start);
          const u32 buf_group = (start / half_batch) & 1;
          const u32 slot_base = buf_group * half_batch;

          for (u32 i = 0; i < cnt; ++i)
          {
            u8 *slot = stage_base + (size_t)(slot_base + i) * slot_stride;
            out_futs[i] = parpar.getOutput(start + i, slot + data_offset);
          }

          const u8 *base_ptrs[NUM_TRANSFER_BUFFERS / 2];
          for (u32 i = 0; i < cnt; ++i)
          {
            if (!out_futs[i].get())
            {
              serr << "Internal checksum failure in recovery packet " << recoverypackets[start + i].Exponent() << std::endl;
              return false;
            }
            u8 *slot = stage_base + (size_t)(slot_base + i) * slot_stride;
            memcpy(slot + hdr_offset, &recoverypackets[start + i].Header(), pkt_hdr_size);
            base_ptrs[i] = slot + hdr_offset + offsetof(PACKET_HEADER, setid);
          }

          MD5Hash hashes[NUM_TRANSFER_BUFFERS / 2];
          if (cnt >= 2)
          {
            if (!out_md5 || out_md5_lanes != cnt)
            {
              out_md5.reset(new MD5Multi((int)cnt));
              out_md5_lanes = cnt;
            }
            else
            {
              out_md5->reset();
            }

            const void *slice_ptrs[NUM_TRANSFER_BUFFERS / 2];
            for (size_t off = 0; off < hash_len; off += kHashSlice)
            {
              const size_t step = std::min<size_t>(kHashSlice, hash_len - off);
              for (u32 i = 0; i < cnt; ++i)
                slice_ptrs[i] = base_ptrs[i] + off;
              out_md5->update(slice_ptrs, step);
            }
            out_md5->end();
            out_md5->get(hashes);
          }
          else
          {
            MD5Single s;
            s.update(base_ptrs[0], hash_len);
            s.end(hashes[0].hash);
          }

          for (u32 i = 0; i < cnt; ++i)
          {
            u8 *slot = stage_base + (size_t)(slot_base + i) * slot_stride;
            memcpy(slot + hdr_offset + offsetof(PACKET_HEADER, hash), &hashes[i], sizeof(MD5Hash));
          }

          if (writer_th.joinable())
          {
            writer_th.join();
            if (!writer_ok)
              return false;
          }

          MD5Hash write_hashes[NUM_TRANSFER_BUFFERS / 2];
          for (u32 i = 0; i < cnt; ++i)
            write_hashes[i] = hashes[i];

          writer_th = std::thread([this, &writer_ok, stage_base, slot_stride, hdr_offset, pkt_hdr_size, blocklength, start, cnt, slot_base, write_hashes]() {
            for (u32 i = 0; i < cnt; ++i)
            {
              u8 *slot = stage_base + (size_t)(slot_base + i) * slot_stride;
              if (!recoverypackets[start + i].WritePacketWithHash(write_hashes[i], slot + hdr_offset, pkt_hdr_size + blocklength))
              {
                writer_ok = false;
                return;
              }
            }
          });
        }

        if (writer_th.joinable())
        {
          writer_th.join();
          if (!writer_ok)
            return false;
        }
      }
    }
    else
#endif
    {
      const u32 half_batch = std::max<u32>(1, transfer_buffers / 2);
      std::future<bool> outbufavail[NUM_TRANSFER_BUFFERS / 2];
      struct OutBufArrayGuard {
        std::future<bool> (&futs)[NUM_TRANSFER_BUFFERS / 2];
        ~OutBufArrayGuard() {
          for (size_t i = 0; i < NUM_TRANSFER_BUFFERS / 2; ++i) {
            if (futs[i].valid()) futs[i].wait();
          }
        }
      } outbufavail_guard{outbufavail};

      std::thread writer_th;
      struct WriterJoinGuard {
        std::thread &th;
        ~WriterJoinGuard() { if (th.joinable()) th.join(); }
      } writer_guard{writer_th};
      bool writer_ok = true;

      for (u32 start = 0; start < recoveryblockcount; start += half_batch)
      {
        const u32 cnt = std::min<u32>(half_batch, recoveryblockcount - start);
        const u32 buf_group = (start / half_batch) & 1;
        const u32 slot_base = buf_group * half_batch;

        for (u32 i = 0; i < cnt; ++i)
        {
          void *slot = (char*)transferbuffer + chunksize * (slot_base + i);
          outbufavail[i] = parpar.getOutput(start + i, slot);
        }

        for (u32 i = 0; i < cnt; ++i)
        {
          if (!outbufavail[i].get())
          {
            serr << "Internal checksum failure in recovery packet " << recoverypackets[start + i].Exponent() << std::endl;
            return false;
          }
        }

        const u32 hthreads = std::min<u32>(effective_nthreads, cnt);
        if (hthreads <= 1 || blocklength < 256 * 1024)
        {
          for (u32 i = 0; i < cnt; ++i)
          {
            void *slot = (char*)transferbuffer + chunksize * (slot_base + i);
            recoverypackets[start + i].UpdateHash(blocklength, slot);
          }
        }
        else
        {
          std::atomic<u32> next_pkt(0);
          std::vector<std::thread> hworkers;
          hworkers.reserve(hthreads);
          for (u32 w = 0; w < hthreads; ++w)
          {
            hworkers.emplace_back([&, start, cnt, slot_base]() {
              for (;;)
              {
                u32 i = next_pkt.fetch_add(1, std::memory_order_relaxed);
                if (i >= cnt)
                  break;
                void *slot = (char*)transferbuffer + chunksize * (slot_base + i);
                recoverypackets[start + i].UpdateHash(blocklength, slot);
              }
            });
          }
          for (auto &hw : hworkers)
            hw.join();
        }

        if (writer_th.joinable())
        {
          writer_th.join();
          if (!writer_ok)
            return false;
        }

        writer_th = std::thread([this, &writer_ok, start, cnt, slot_base, blockoffset, blocklength]() {
          for (u32 i = 0; i < cnt; ++i)
          {
            void *slot = (char*)transferbuffer + chunksize * (slot_base + i);
            if (!recoverypackets[start + i].WriteBlockData(blockoffset, blocklength, slot))
            {
              writer_ok = false;
              return;
            }
          }
        });
      }

      if (writer_th.joinable())
      {
        writer_th.join();
        if (!writer_ok)
          return false;
      }
    }
  }

  if (use_async_hash)
  {
    async_hash.finish_and_join();
    if (async_hash.failed.load(std::memory_order_relaxed))
      return false;
  }

  if (noiselevel > nlQuiet)
    sout << "Wrote " << recoveryblockcount * blocklength << " bytes to disk" << std::endl;

  return true;
}

// Finish computation of the recovery packets and write the headers to disk.
bool Par2Creator::WriteRecoveryPacketHeaders(void)
{
  // For each recovery packet
  for (std::vector<RecoveryPacket>::iterator recoverypacket = recoverypackets.begin();
       recoverypacket != recoverypackets.end();
       ++recoverypacket)
  {
    // Finish the packet header and write it to disk
    if (!recoverypacket->WriteHeader())
      return false;
  }

  return true;
}

bool Par2Creator::FinishFileHashComputation(void)
{
  // If we deferred the computation of the full file hash, then we finish it now
  if (deferhashcomputation)
  {
    // For each source file
    std::vector<Par2CreatorSourceFile*>::iterator sourcefile = sourcefiles.begin();

    while (sourcefile != sourcefiles.end())
    {
      (*sourcefile)->FinishHashes();

      ++sourcefile;
    }
  }

  return true;
}

// Fill in all remaining details in the critical packets.
bool Par2Creator::FinishCriticalPackets(void)
{
  // Get the setid from the main packet
  const MD5Hash &setid = mainpacket->SetId();

  for (std::list<CriticalPacket*>::iterator criticalpacket=criticalpackets.begin();
       criticalpacket!=criticalpackets.end();
       criticalpacket++)
  {
    // Store the setid in each of the critical packets
    // and compute the packet_hash of each one.

    (*criticalpacket)->FinishPacket(setid);
  }

  return true;
}

// Write all other critical packets to disk.
bool Par2Creator::WriteCriticalPackets(void)
{
  std::list<CriticalPacketEntry>::const_iterator packetentry = criticalpacketentries.begin();

  // For each critical packet
  while (packetentry != criticalpacketentries.end())
  {
    // Write it to disk
    if (!packetentry->WritePacket())
      return false;

    ++packetentry;
  }

  return true;
}

// Close all files.
bool Par2Creator::CloseFiles(void)
{
//  // Close each source file.
//  for (std::vector<Par2CreatorSourceFile*>::iterator sourcefile = sourcefiles.begin();
//       sourcefile != sourcefiles.end();
//       ++sourcefile)
//  {
//    (*sourcefile)->Close();
//  }

  // Close each recovery file.
  for (std::vector<DiskFile>::iterator recoveryfile = recoveryfiles.begin();
       recoveryfile != recoveryfiles.end();
       ++recoveryfile)
  {
    recoveryfile->Close();
  }

  return true;
}
