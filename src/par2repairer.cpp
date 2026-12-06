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
#include "hasher.h"
#include <condition_variable>

#ifdef _MSC_VER
#ifdef _DEBUG
#undef THIS_FILE
static char THIS_FILE[]=__FILE__;
#define new DEBUG_NEW
#endif
#endif


// static variable
u32 Par2Repairer::filethreads = _FILE_THREADS;


Par2Repairer::Par2Repairer(std::ostream &sout, std::ostream &serr, const NoiseLevel noiselevel)
: sout(sout)
, serr(serr)
, noiselevel(noiselevel)
, searchpath()
, basepath()
, setid()
, recoverypacketmap()
, diskFileMap()
, sourcefilemap()
, sourcefiles()
, verifylist()
, backuplist()
, par2list()
, sourceblocks()
, targetblocks()
, blockverifiable(false)
, verificationhashtable()
, unverifiablesourcefiles()
, inputblocks()
, copyblocks()
, outputblocks()
, rs()
{
  setup_hasher();

  skipdata = false;
  skipleaway = 0;

  firstpacket = true;
  mainpacket = 0;
  creatorpacket = 0;

  blocksize = 0;
  chunksize = 0;

  sourceblockcount = 0;
  availableblockcount = 0;
  missingblockcount = 0;

  memset(windowtable, 0, sizeof(windowtable));

  blocksallocated = false;

  completefilecount = 0;
  renamedfilecount = 0;
  damagedfilecount = 0;
  missingfilecount = 0;

  transferbuffer = 0;
  effective_nthreads = 1;
  auto_filethreads = false;
  iomode = ioAuto;
  enableprefetch = true;
  scan_allow_helper = false;
  active_scan_helpers.store(0, std::memory_order_relaxed);
}

Par2Repairer::~Par2Repairer(void)
{
  delete [] (u8*)transferbuffer;

  parpar.deinit();

  std::map<u32,RecoveryPacket*>::iterator rp = recoverypacketmap.begin();
  while (rp != recoverypacketmap.end())
  {
    delete (*rp).second;

    ++rp;
  }

  std::map<MD5Hash,Par2RepairerSourceFile*>::iterator sf = sourcefilemap.begin();
  while (sf != sourcefilemap.end())
  {
    Par2RepairerSourceFile *sourcefile = (*sf).second;
    delete sourcefile;

    ++sf;
  }

  delete mainpacket;
  delete creatorpacket;
}

Result Par2Repairer::Process(
			     const size_t memorylimit,
			     const std::string &_basepath,
			     const u32 nthreads,
			     const u32 _filethreads,
			     std::string parfilename,
			     const std::vector<std::string> &_extrafiles,
			     const bool dorepair,   // derived from operation
			     const bool purgefiles,
			     const bool renameonly,
			     const bool _skipdata,
			     const u64 _skipleaway,
			     const IOMode _iomode,
			     const bool _enableprefetch
			     )
{
  effective_nthreads = nthreads ? nthreads : std::max<u32>(1, std::thread::hardware_concurrency());
  auto_filethreads = (_filethreads == 0);
  filethreads = _filethreads ? _filethreads : effective_nthreads;
  iomode = _iomode;
  enableprefetch = _enableprefetch;

  // Should we skip data whilst scanning files
  skipdata = _skipdata;

  // How much leaway should we allow when scanning files
  skipleaway = _skipleaway;

  // Get filenames from the command line
  basepath = _basepath;
  std::vector<std::string> extrafiles = _extrafiles;

  // Determine the searchpath from the location of the main PAR2 file
  std::string name;
  DiskFile::SplitFilename(parfilename, searchpath, name);

  par2list.push_back(parfilename);

  // Load packets from the main PAR2 file
  if (!LoadPacketsFromFile(searchpath + name))
    return eLogicError;

  // Load packets from other PAR2 files with names based on the original PAR2 file
  if (!LoadPacketsFromOtherFiles(parfilename))
    return eLogicError;

  // Load packets from any other PAR2 files whose names are given on the command line
  if (!LoadPacketsFromExtraFiles(extrafiles))
    return eLogicError;

  if (noiselevel > nlQuiet)
    sout << '\n';

  // Check that the packets are consistent and discard any that are not
  if (!CheckPacketConsistency())
    return eInsufficientCriticalData;

  // Use the information in the main packet to get the source files
  // into the correct order and determine their filenames
  if (!CreateSourceFileList())
    return eLogicError;

  // Determine the total number of DataBlocks for the recoverable source files
  // The allocate the DataBlocks and assign them to each source file
  if (!AllocateSourceBlocks())
    return eLogicError;

  // Create a verification hash table for all files for which we have not
  // found a complete version of the file and for which we have
  // a verification packet
  if (!PrepareVerificationHashTable())
    return eLogicError;

  // Compute the table for the sliding CRC computation
  if (!ComputeWindowTable())
    return eLogicError;

  // Attempt to verify all of the source files
  if (!VerifySourceFiles(basepath, extrafiles))
    return eFileIOError;

  if (completefilecount < mainpacket->RecoverableFileCount())
  {
    // Scan any extra files specified on the command line
    if (!VerifyExtraFiles(extrafiles, basepath, renameonly))
      return eLogicError;
  }

  // Find out how much data we have found
  UpdateVerificationResults();

  if (noiselevel > nlSilent)
    sout << '\n';

  // Check the verification results and report the results
  if (!CheckVerificationResults())
    return eRepairNotPossible;

  // Are any of the files incomplete
  if (completefilecount < mainpacket->RecoverableFileCount())
  {
    // Do we want to carry out a repair
    if (dorepair)
    {
      if (noiselevel > nlSilent)
        sout << '\n';

      // Rename any damaged or missnamed target files.
      if (!RenameTargetFiles())
        return eFileIOError;

      // Are we still missing any files
      if (completefilecount < mainpacket->RecoverableFileCount())
      {
        // Work out which files are being repaired, create them, and allocate
        // target DataBlocks to them, and remember them for later verification.
        if (!CreateTargetFiles())
          return eFileIOError;

        if (nthreads != 0)
          rs.setNumThreads(nthreads);

        // Work out which data blocks are available, which need to be copied
        // directly to the output, and which need to be recreated, and compute
        // the appropriate Reed Solomon matrix.
        if (!ComputeRSmatrix())
        {
          // Delete all of the partly reconstructed files
          DeleteIncompleteTargetFiles();
          return eFileIOError;
        }

        if (noiselevel > nlSilent)
          sout << '\n';

        // Allocate memory buffers for reading and writing data to disk.
        if (!AllocateBuffers(memorylimit))
        {
          // Delete all of the partly reconstructed files
          DeleteIncompleteTargetFiles();
          return eMemoryError;
        }

        // Init ParPar backend
        if (!parpar.init(chunksize, {{&parparcpu, 0, (size_t)chunksize}}))
        {
          DeleteIncompleteTargetFiles();
          return eLogicError;
        }
        if (nthreads != 0)
          parparcpu.setNumThreads(nthreads);

        // If there aren't many input blocks, restrict the submission batch size
        u32 inputbatch = 0;
        if (sourceblockcount < NUM_PARPAR_BUFFERS*2)
          inputbatch = (sourceblockcount + 1) / 2;

        if (!parparcpu.init(GF16_AUTO, inputbatch) || !parpar.setRecoverySlices(missingblockcount))
        {
          DeleteIncompleteTargetFiles();
          return eMemoryError;
        }

        if (noiselevel >= nlNoisy)
        {
          sout << "Multiply method: " << parparcpu.getMethodName() << '\n';
          if (noiselevel >= nlDebug)
          {
            sout << "[DEBUG] Compute tile size: " << parparcpu.getChunkLen()
              << "\n[DEBUG] Compute block grouping: " << parparcpu.getInputBatchSize() << '\n';
          }
          sout << std::endl;
        }

        // Set the total amount of data to be processed.
        ProgressMeter<u64> progress(sout, missingblockcount > 0 ? "Repairing: " : "Processing: ", blocksize * sourceblockcount);

        // Start at an offset of 0 within a block.
        u64 blockoffset = 0;
        while (blockoffset < blocksize) // Continue until the end of the block.
        {
          // Work out how much data to process this time.
          size_t blocklength = (size_t)std::min((u64)chunksize, blocksize-blockoffset);
          if (!parpar.setCurrentSliceSize(blocklength))
          {
            DeleteIncompleteTargetFiles();
            return eMemoryError;
          }

          // Read source data, process it through the RS matrix and write it to disk.
          if (!ProcessData(blockoffset, blocklength, progress))
          {
            // Delete all of the partly reconstructed files
            DeleteIncompleteTargetFiles();
            return eFileIOError;
          }

          // Advance to the need offset within each block
          blockoffset += blocklength;
        }

        if (noiselevel > nlSilent)
          sout << "\nVerifying repaired files:\n" << std::endl;

        // Verify that all of the reconstructed target files are now correct
        if (!VerifyTargetFiles(basepath))
        {
          // Delete all of the partly reconstructed files
          DeleteIncompleteTargetFiles();
          return eFileIOError;
        }
      }

      // Are all of the target files now complete?
      if (completefilecount<mainpacket->RecoverableFileCount())
      {
        serr << "Repair Failed." << std::endl;
        return eRepairFailed;
      }
      else
      {
        if (noiselevel > nlSilent)
          sout << "\nRepair complete." << std::endl;
      }
    }
    else
    {
      return eRepairPossible;
    }
  }

  if (purgefiles == true)
  {
    RemoveBackupFiles();
    RemoveParFiles();
  }

  return eSuccess;
}

// Load the packets from the specified file
bool Par2Repairer::LoadPacketsFromFile(std::string filename)
{
  // Skip the file if it has already been processed
  if (diskFileMap.Find(filename) != 0)
  {
    return true;
  }

  DiskFile *diskfile = new DiskFile(sout, serr, output_lock);

  // Open the file
  if (!diskfile->Open(filename))
  {
    // If we could not open the file, ignore the error and
    // proceed to the next file
    delete diskfile;
    return true;
  }

  if (noiselevel > nlSilent)
  {
    std::string path;
    std::string name;
    DiskFile::SplitFilename(filename, path, name);
    sout << "Loading \"" << name << "\"." << std::endl;
  }

  // How many useable packets have we found
  u32 packets = 0;

  // How many recovery packets were there
  u32 recoverypackets = 0;

  // How big is the file
  u64 filesize = diskfile->FileSize();
  if (filesize > 0)
  {
    // Allocate a buffer to read data into
    // The buffer should be large enough to hold a whole
    // critical packet (i.e. file verification, file description, main,
    // and creator), but not necessarily a whole recovery packet.
    size_t buffersize = (size_t)std::min((u64)1048576, filesize);
    u8 *buffer = new u8[buffersize];

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
    std::vector<u8> batchbuf;
    std::unique_ptr<MD5Multi> batch_md5;
    size_t batch_md5_count = 0;
#endif

    // Progress indicator
    ProgressMeter<u64> progress(sout, "Loading: ", filesize);

    // Start at the beginning of the file
    u64 offset = 0;

    // Continue as long as there is at least enough for the packet header
    while (offset + sizeof(PACKET_HEADER) <= filesize)
    {
      if (noiselevel > nlQuiet)
        progress.Update(offset);

      // Attempt to read the next packet header
      PACKET_HEADER header;
      if (!diskfile->Read(offset, &header, sizeof(header)))
        break;

      // Does this look like it might be a packet
      if (packet_magic != header.magic)
      {
        offset++;

        // Is there still enough for at least a whole packet header
        while (offset + sizeof(PACKET_HEADER) <= filesize)
        {
          // How much can we read into the buffer
          size_t want = (size_t)std::min((u64)buffersize, filesize-offset);

          // Fill the buffer
          if (!diskfile->Read(offset, buffer, want))
          {
            offset = filesize;
            break;
          }

          // Scan the buffer for the magic value
          u8 *current = buffer;
          u8 *limit = &buffer[want-sizeof(PACKET_HEADER)];
          while (current <= limit && packet_magic != ((PACKET_HEADER*)current)->magic)
          {
            current++;
          }

          // What file offset did we reach
          offset += current-buffer;

          // Did we find the magic
          if (current <= limit)
          {
            memcpy(&header, current, sizeof(header));
            break;
          }
        }

        // Did we reach the end of the file
        if (offset + sizeof(PACKET_HEADER) > filesize)
        {
          break;
        }
      }

      // We have found the magic

      // Check the packet length
      if (sizeof(PACKET_HEADER) > header.length || // packet length is too small
          0 != (header.length & 3) ||              // packet length is not a multiple of 4
          filesize < offset + header.length)       // packet would extend beyond the end of the file
      {
        offset++;
        continue;
      }

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
      // Fast path 1: window-batched MD5Multi verification for recovery packets
      // (4 KiB..2 MiB), continuing across interleaved small critical packets.
      if (recoveryblockpacket_type == header.type &&
          header.length >= 4096 &&
          header.length <= 2 * 1024 * 1024 &&
          offset + 2 * (u64)header.length <= filesize)
      {
        const size_t pktlen = (size_t)header.length;
        const size_t want_bytes = (size_t)std::min<u64>(8 * 1024 * 1024, filesize - offset);
        if (want_bytes >= 2 * pktlen)
        {
          if (batchbuf.size() < want_bytes)
            batchbuf.resize(want_bytes);

          if (diskfile->Read(offset, batchbuf.data(), want_bytes))
          {
            struct WindowPkt {
              size_t buf_off;
              PACKET_HEADER hdr;
              int rec_slot;
            };
            std::vector<WindowPkt> wpkt;
            wpkt.reserve(64);
            const void *ptrs[32];
            size_t rec_count = 0;
            size_t pos = 0;

            while (pos + sizeof(PACKET_HEADER) <= want_bytes)
            {
              const u8 *p = batchbuf.data() + pos;
              PACKET_HEADER h;
              memcpy(&h, p, sizeof(PACKET_HEADER));
              if (h.magic != packet_magic ||
                  sizeof(PACKET_HEADER) > h.length ||
                  0 != (h.length & 3) ||
                  pos + (u64)h.length > want_bytes)
                break;

              if (h.type == recoveryblockpacket_type)
              {
                if ((u64)h.length != (u64)pktlen || rec_count >= 32)
                  break;
                ptrs[rec_count] = p + offsetof(PACKET_HEADER, setid);
                wpkt.push_back({pos, h, (int)rec_count});
                ++rec_count;
              }
              else if (h.length <= 1024 * 1024)
              {
                wpkt.push_back({pos, h, -1});
              }
              else
              {
                break;
              }
              pos += (size_t)h.length;
            }

            if (rec_count >= 2)
            {
              if (!batch_md5 || batch_md5_count != rec_count)
              {
                batch_md5.reset(new MD5Multi((int)rec_count));
                batch_md5_count = rec_count;
              }
              else
              {
                batch_md5->reset();
              }

              batch_md5->update(ptrs, pktlen - offsetof(PACKET_HEADER, setid));
              batch_md5->end();

              MD5Hash rec_hashes[32];
              batch_md5->get(rec_hashes);

              const u64 batch_start = offset;
              for (const auto &item : wpkt)
              {
                const u64 pkt_off = batch_start + item.buf_off;
                MD5Hash computed;
                if (item.rec_slot >= 0)
                {
                  computed = rec_hashes[item.rec_slot];
                }
                else
                {
                  MD5Single s;
                  s.update(batchbuf.data() + item.buf_off + offsetof(PACKET_HEADER, setid),
                           (size_t)item.hdr.length - offsetof(PACKET_HEADER, setid));
                  s.end(computed.hash);
                }

                if (computed != item.hdr.hash)
                {
                  // Corrupt packet: fall back to exact byte-by-byte magic scan.
                  offset = pkt_off + 1;
                  break;
                }

                if (firstpacket)
                {
                  setid = item.hdr.setid;
                  firstpacket = false;
                }

                if (setid == item.hdr.setid)
                {
                  PACKET_HEADER hcopy = item.hdr;
                  if (recoveryblockpacket_type == hcopy.type)
                  {
                    leu32 raw_exp;
                    memcpy(&raw_exp, batchbuf.data() + item.buf_off + sizeof(PACKET_HEADER), sizeof(raw_exp));
                    if (LoadRecoveryPacket(diskfile, pkt_off, hcopy, raw_exp))
                    {
                      recoverypackets++;
                      packets++;
                    }
                  }
                  else if (fileverificationpacket_type == hcopy.type)
                  {
                    if (LoadVerificationPacket(diskfile, pkt_off, hcopy))
                      packets++;
                  }
                  else if (filedescriptionpacket_type == hcopy.type)
                  {
                    if (LoadDescriptionPacket(diskfile, pkt_off, hcopy))
                      packets++;
                  }
                  else if (mainpacket_type == hcopy.type)
                  {
                    if (LoadMainPacket(diskfile, pkt_off, hcopy))
                      packets++;
                  }
                  else if (creatorpacket_type == hcopy.type)
                  {
                    if (LoadCreatorPacket(diskfile, pkt_off, hcopy))
                      packets++;
                  }
                }

                offset = pkt_off + item.hdr.length;
              }

              continue;
            }
          }
        }
      }
#endif

      // Fast path 2: for large recovery packets (> 2 MiB), pre-scan packet
      // headers and verify packet MD5 hashes in parallel across worker threads.
      if (effective_nthreads > 1 &&
          recoveryblockpacket_type == header.type &&
          header.length > 2 * 1024 * 1024 &&
          offset + 2 * (u64)header.length <= filesize)
      {
        struct LargePkt {
          u64 file_off;
          PACKET_HEADER hdr;
          leu32 raw_exp;
          bool valid;
        };
        std::vector<LargePkt> lpkts;
        lpkts.reserve(64);
        u64 scan_off = offset;
        size_t lrec_count = 0;

        while (scan_off + sizeof(PACKET_HEADER) <= filesize && lrec_count < 256 && lpkts.size() < 256)
        {
          PACKET_HEADER h;
          if (!diskfile->Read(scan_off, &h, sizeof(h)))
            break;
          if (h.magic != packet_magic ||
              sizeof(PACKET_HEADER) > h.length ||
              0 != (h.length & 3) ||
              filesize < scan_off + h.length)
            break;

          leu32 raw_exp = 0;
          if (h.type == recoveryblockpacket_type)
          {
            if (h.length <= sizeof(RECOVERYBLOCKPACKET))
              break;
            if (!diskfile->Read(scan_off + sizeof(PACKET_HEADER), &raw_exp, sizeof(raw_exp)))
              break;
            ++lrec_count;
          }
          lpkts.push_back({scan_off, h, raw_exp, false});
          scan_off += h.length;
        }

        if (lrec_count >= 2)
        {
          // Use single stream in sequential mode; otherwise cap parallel packet streams.
          const std::string fname = diskfile->FileName();
          const u32 max_pkt_streams = (iomode == ioParallel) ? 8 : 4;
          const u32 nworkers = (iomode == ioSequential)
            ? 1
            : std::min<u32>(std::min<u32>(effective_nthreads, max_pkt_streams), (u32)lpkts.size());
          std::vector<std::thread> workers;
          workers.reserve(nworkers);

          for (u32 w = 0; w < nworkers; ++w)
          {
            const size_t start_idx = ((size_t)w * lpkts.size()) / nworkers;
            const size_t end_idx = ((size_t)(w + 1) * lpkts.size()) / nworkers;
            workers.emplace_back([&, this, start_idx, end_idx]() {
              DiskFile local_df(sout, serr, output_lock);
              if (!local_df.Open(fname, filesize))
                return;
              const size_t lbuf_size = 2 * 1024 * 1024;
              std::unique_ptr<u8[]> lbuf(new u8[lbuf_size]);
              for (size_t idx = start_idx; idx < end_idx; ++idx)
              {
                LargePkt &lp = lpkts[idx];
                MD5Single ctx;
                ctx.update(&lp.hdr.setid, sizeof(PACKET_HEADER) - offsetof(PACKET_HEADER, setid));
                u64 cur = lp.file_off + sizeof(PACKET_HEADER);
                const u64 end = lp.file_off + lp.hdr.length;
                bool ok = true;
                while (cur < end)
                {
                  size_t want = (size_t)std::min<u64>(lbuf_size, end - cur);
                  if (!local_df.Read(cur, lbuf.get(), want))
                  {
                    ok = false;
                    break;
                  }
                  ctx.update(lbuf.get(), want);
                  cur += want;
                }
                if (ok)
                {
                  MD5Hash h;
                  ctx.end(h.hash);
                  lp.valid = (h == lp.hdr.hash);
                }
              }
              local_df.Close();
            });
          }
          for (auto &w : workers)
            w.join();

          for (auto &lp : lpkts)
          {
            if (!lp.valid)
            {
              offset = lp.file_off + 1;
              break;
            }
            if (firstpacket)
            {
              setid = lp.hdr.setid;
              firstpacket = false;
            }
            if (setid == lp.hdr.setid)
            {
              if (recoveryblockpacket_type == lp.hdr.type)
              {
                if (LoadRecoveryPacket(diskfile, lp.file_off, lp.hdr, lp.raw_exp))
                {
                  recoverypackets++;
                  packets++;
                }
              }
              else if (fileverificationpacket_type == lp.hdr.type)
              {
                if (LoadVerificationPacket(diskfile, lp.file_off, lp.hdr))
                  packets++;
              }
              else if (filedescriptionpacket_type == lp.hdr.type)
              {
                if (LoadDescriptionPacket(diskfile, lp.file_off, lp.hdr))
                  packets++;
              }
              else if (mainpacket_type == lp.hdr.type)
              {
                if (LoadMainPacket(diskfile, lp.file_off, lp.hdr))
                  packets++;
              }
              else if (creatorpacket_type == lp.hdr.type)
              {
                if (LoadCreatorPacket(diskfile, lp.file_off, lp.hdr))
                  packets++;
              }
            }
            offset = lp.file_off + lp.hdr.length;
          }

          continue;
        }
      }

      // Compute the MD5 Hash of the packet
      MD5Context context;
      context.Update(&header.setid, sizeof(header)-offsetof(PACKET_HEADER, setid));

      // How much more do I need to read to get the whole packet
      u64 current = offset+sizeof(PACKET_HEADER);
      u64 limit = offset+header.length;
      while (current < limit)
      {
        size_t want = (size_t)std::min((u64)buffersize, limit-current);

        if (!diskfile->Read(current, buffer, want))
          break;

        context.Update(buffer, want);

        current += want;
      }

      // Did the whole packet get processed
      if (current<limit)
      {
        offset++;
        continue;
      }

      // Check the calculated packet hash against the value in the header
      MD5Hash hash;
      context.Final(hash);
      if (hash != header.hash)
      {
        offset++;
        continue;
      }

      // If this is the first packet that we have found then record the setid
      if (firstpacket)
      {
        setid = header.setid;
        firstpacket = false;
      }

      // Is the packet from the correct set
      if (setid == header.setid)
      {
        // Is it a packet type that we are interested in
        if (recoveryblockpacket_type == header.type)
        {
          if (LoadRecoveryPacket(diskfile, offset, header))
          {
            recoverypackets++;
            packets++;
          }
        }
        else if (fileverificationpacket_type == header.type)
        {
          if (LoadVerificationPacket(diskfile, offset, header))
          {
            packets++;
          }
        }
        else if (filedescriptionpacket_type == header.type)
        {
          if (LoadDescriptionPacket(diskfile, offset, header))
          {
            packets++;
          }
        }
        else if (mainpacket_type == header.type)
        {
          if (LoadMainPacket(diskfile, offset, header))
          {
            packets++;
          }
        }
        else if (creatorpacket_type == header.type)
        {
          if (LoadCreatorPacket(diskfile, offset, header))
          {
            packets++;
          }
        }
      }

      // Advance to the next packet
      offset += header.length;
    }
    if (noiselevel > nlQuiet)
      progress.Update(offset);

    delete [] buffer;
  }

  // We have finished with the file for now
  diskfile->Close();

  // Did we actually find any interesting packets
  if (packets > 0)
  {
    if (noiselevel > nlQuiet)
    {
      sout << "Loaded " << packets << " new packets";
      if (recoverypackets > 0) sout << " including " << recoverypackets << " recovery blocks";
      sout << std::endl;
    }

    // Remember that the file was processed
    bool success = diskFileMap.Insert(diskfile);
    assert(success);
  }
  else
  {
    if (noiselevel > nlQuiet)
      sout << "No new packets found" << std::endl;
    delete diskfile;
  }

  return true;
}

// Finish loading a recovery packet
bool Par2Repairer::LoadRecoveryPacket(DiskFile *diskfile, u64 offset, PACKET_HEADER &header)
{
  RecoveryPacket *packet = new RecoveryPacket;

  // Load the packet from disk
  if (!packet->Load(diskfile, offset, header))
  {
    delete packet;
    return false;
  }

  // What is the exponent value of this recovery packet
  u32 exponent = packet->Exponent();

  // Try to insert the new packet into the recovery packet map
  std::pair<std::map<u32,RecoveryPacket*>::const_iterator, bool> location = recoverypacketmap.insert(std::pair<u32,RecoveryPacket*>(exponent, packet));

  // Did the insert fail
  if (!location.second)
  {
    // The packet must be a duplicate of one we already have
    delete packet;
    return false;
  }

  return true;
}

bool Par2Repairer::LoadRecoveryPacket(DiskFile *diskfile, u64 offset, PACKET_HEADER &header, const leu32 &raw_exponent)
{
  RecoveryPacket *packet = new RecoveryPacket;

  if (!packet->Load(diskfile, offset, header, raw_exponent))
  {
    delete packet;
    return false;
  }

  u32 exponent = packet->Exponent();
  std::pair<std::map<u32,RecoveryPacket*>::const_iterator, bool> location = recoverypacketmap.insert(std::pair<u32,RecoveryPacket*>(exponent, packet));
  if (!location.second)
  {
    delete packet;
    return false;
  }

  return true;
}

// Finish loading a file description packet
bool Par2Repairer::LoadDescriptionPacket(DiskFile *diskfile, u64 offset, PACKET_HEADER &header)
{
  DescriptionPacket *packet = new DescriptionPacket;

  // Load the packet from disk
  if (!packet->Load(diskfile, offset, header))
  {
    delete packet;
    return false;
  }

  // What is the fileid
  const MD5Hash &fileid = packet->FileId();

  // Look up the fileid in the source file map for an existing source file entry
  std::map<MD5Hash, Par2RepairerSourceFile*>::iterator sfmi = sourcefilemap.find(fileid);
  Par2RepairerSourceFile *sourcefile = (sfmi == sourcefilemap.end()) ? 0 :sfmi->second;

  // Was there an existing source file
  if (sourcefile)
  {
    // Does the source file already have a description packet
    if (sourcefile->GetDescriptionPacket())
    {
      // Yes. We don't need another copy
      delete packet;
      return false;
    }
    else
    {
      // No. Store the packet in the source file
      sourcefile->SetDescriptionPacket(packet);
      return true;
    }
  }
  else
  {
    // Create a new source file for the packet
    sourcefile = new Par2RepairerSourceFile(packet, NULL);

    // Record the source file in the source file map
    sourcefilemap.insert(std::pair<MD5Hash, Par2RepairerSourceFile*>(fileid, sourcefile));

    return true;
  }
}

// Finish loading a file verification packet
bool Par2Repairer::LoadVerificationPacket(DiskFile *diskfile, u64 offset, PACKET_HEADER &header)
{
  VerificationPacket *packet = new VerificationPacket;

  // Load the packet from disk
  if (!packet->Load(diskfile, offset, header))
  {
    delete packet;
    return false;
  }

  // What is the fileid
  const MD5Hash &fileid = packet->FileId();

  // Look up the fileid in the source file map for an existing source file entry
  std::map<MD5Hash, Par2RepairerSourceFile*>::iterator sfmi = sourcefilemap.find(fileid);
  Par2RepairerSourceFile *sourcefile = (sfmi == sourcefilemap.end()) ? 0 :sfmi->second;

  // Was there an existing source file
  if (sourcefile)
  {
    // Does the source file already have a verification packet
    if (sourcefile->GetVerificationPacket())
    {
      // Yes. We don't need another copy.
      delete packet;
      return false;
    }
    else
    {
      // No. Store the packet in the source file
      sourcefile->SetVerificationPacket(packet);

      return true;
    }
  }
  else
  {
    // Create a new source file for the packet
    sourcefile = new Par2RepairerSourceFile(NULL, packet);

    // Record the source file in the source file map
    sourcefilemap.insert(std::pair<MD5Hash, Par2RepairerSourceFile*>(fileid, sourcefile));

    return true;
  }
}

// Finish loading the main packet
bool Par2Repairer::LoadMainPacket(DiskFile *diskfile, u64 offset, PACKET_HEADER &header)
{
  // Do we already have a main packet
  if (0 != mainpacket)
    return false;

  MainPacket *packet = new MainPacket;

  // Load the packet from disk;
  if (!packet->Load(diskfile, offset, header))
  {
    delete packet;
    return false;
  }

  mainpacket = packet;

  return true;
}

// Finish loading the creator packet
bool Par2Repairer::LoadCreatorPacket(DiskFile *diskfile, u64 offset, PACKET_HEADER &header)
{
  // Do we already have a creator packet
  if (0 != creatorpacket)
    return false;

  CreatorPacket *packet = new CreatorPacket;

  // Load the packet from disk;
  if (!packet->Load(diskfile, offset, header))
  {
    delete packet;
    return false;
  }

  creatorpacket = packet;

  return true;
}

// Load packets from other PAR2 files with names based on the original PAR2 file
bool Par2Repairer::LoadPacketsFromOtherFiles(std::string filename)
{
  // Split the original PAR2 filename into path and name parts
  std::string path;
  std::string name;
  DiskFile::SplitFilename(filename, path, name);

  std::string::size_type where;

  // Trim ".par2" off of the end original name

  // Look for the last "." in the filename
  while (std::string::npos != (where = name.find_last_of('.')))
  {
    // Trim what follows the last .
    std::string tail = name.substr(where+1);
    name = name.substr(0,where);

    // Was what followed the last "." "par2"
    if (0 == stricmp(tail.c_str(), "par2"))
      break;
  }

  // If what is left ends in ".volNNN-NNN" or ".volNNN+NNN" strip that as well

  // Is there another "."
  if (std::string::npos != (where = name.find_last_of('.')))
  {
    // What follows the "."
    std::string tail = name.substr(where+1);

    // Scan what follows the last "." to see of it matches vol123-456 or vol123+456
    int n = 0;
    std::string::const_iterator p;
    for (p=tail.begin(); p!=tail.end(); ++p)
    {
      char ch = *p;

      if (0 == n)
      {
        if (tolower(ch) == 'v') { n++; } else { break; }
      }
      else if (1 == n)
      {
        if (tolower(ch) == 'o') { n++; } else { break; }
      }
      else if (2 == n)
      {
        if (tolower(ch) == 'l') { n++; } else { break; }
      }
      else if (3 == n)
      {
        if (isdigit(ch)) {} else if (ch == '-' || ch == '+') { n++; } else { break; }
      }
      else if (4 == n)
      {
        if (isdigit(ch)) {} else { break; }
      }
    }

    // If we matched then retain only what precedes the "."
    if (p == tail.end())
    {
      name = name.substr(0,where);
    }
  }

  // Find files called "*.par2" or "name.*.par2"

  {
    std::string wildcard = name.empty() ? "*.par2" : name + ".*.par2";
    std::unique_ptr< std::list<std::string> > files(
					DiskFile::FindFiles(path, wildcard, false)
					);
    par2list.splice(par2list.end(), *files);

    std::string wildcardu = name.empty() ? "*.PAR2" : name + ".*.PAR2";
    std::unique_ptr< std::list<std::string> > filesu(
					 DiskFile::FindFiles(path, wildcardu, false)
					 );
    par2list.splice(par2list.end(), *filesu);

    // Load packets from each file that was found
    for (std::list<std::string>::const_iterator s=par2list.begin(); s!=par2list.end(); ++s)
    {
      LoadPacketsFromFile(*s);
    }

    // delete files;  Taken care of by unique_ptr<>
    // delete filesu;
  }

  return true;
}

// Load packets from any other PAR2 files whose names are given on the command line
bool Par2Repairer::LoadPacketsFromExtraFiles(const std::vector<std::string> &extrafiles)
{
  for (std::vector<std::string>::const_iterator i=extrafiles.begin(); i!=extrafiles.end(); i++)
  {
    std::string filename = *i;

    // If the filename contains ".par2" anywhere
    if (std::string::npos != filename.find(".par2") ||
        std::string::npos != filename.find(".PAR2"))
    {
      LoadPacketsFromFile(filename);
    }
  }

  return true;
}

// Check that the packets are consistent and discard any that are not
bool Par2Repairer::CheckPacketConsistency(void)
{
  // Do we have a main packet
  if (0 == mainpacket)
  {
    // If we don't have a main packet, then there is nothing more that we can do.
    // We cannot verify or repair any files.

    serr << "Main packet not found." << std::endl;
    return false;
  }

  // Remember the block size from the main packet
  blocksize = mainpacket->BlockSize();

  // Check that the recovery blocks have the correct amount of data
  // and discard any that don't
  {
    std::map<u32,RecoveryPacket*>::iterator rp = recoverypacketmap.begin();
    while (rp != recoverypacketmap.end())
    {
      if (rp->second->BlockSize() == blocksize)
      {
        ++rp;
      }
      else
      {
        serr << "Incorrect sized recovery block for exponent " << rp->second->Exponent() << " discarded" << std::endl;

        delete rp->second;
        std::map<u32,RecoveryPacket*>::iterator x = rp++;
        recoverypacketmap.erase(x);
      }
    }
  }

  // Check for source files that have no description packet or where the
  // verification packet has the wrong number of entries and discard them.
  {
    std::map<MD5Hash, Par2RepairerSourceFile*>::iterator sf = sourcefilemap.begin();
    while (sf != sourcefilemap.end())
    {
      // Do we have a description packet
      DescriptionPacket *descriptionpacket = sf->second->GetDescriptionPacket();
      if (descriptionpacket == 0)
      {
        // No description packet

        // Discard the source file
        delete sf->second;
        std::map<MD5Hash, Par2RepairerSourceFile*>::iterator x = sf++;
        sourcefilemap.erase(x);

        continue;
      }

      // Compute and store the block count from the filesize and blocksize
      if (!sf->second->SetBlockCount(blocksize))
      {
        serr << "Too many blocks in source file \"" << descriptionpacket->FileName() << "\" discarded" << std::endl;

        delete sf->second;
        std::map<MD5Hash, Par2RepairerSourceFile*>::iterator x = sf++;
        sourcefilemap.erase(x);

        continue;
      }

      // Do we have a verification packet
      VerificationPacket *verificationpacket = sf->second->GetVerificationPacket();
      if (verificationpacket == 0)
      {
        // No verification packet

        // That is ok, but we won't be able to use block verification.

        // Proceed to the next file.
        ++sf;

        continue;
      }

      // Compare the calculated block count with the verification packet.
      if (sf->second->BlockCount() != verificationpacket->BlockCount())
      {
        // The block counts are different!

        serr << "Incorrectly sized verification packet for \"" << descriptionpacket->FileName() << "\" discarded" << std::endl;

        // Discard the source file

        delete sf->second;
        std::map<MD5Hash, Par2RepairerSourceFile*>::iterator x = sf++;
        sourcefilemap.erase(x);

        continue;
      }

      // Everything is ok.

      // Proceed to the next file
      ++sf;
    }
  }

  if (noiselevel > nlQuiet)
  {
    sout << "There are "
      << mainpacket->RecoverableFileCount()
      << " recoverable files and "
      << mainpacket->TotalFileCount() - mainpacket->RecoverableFileCount()
      << " other files.\n"
         "The block size used was "
      << blocksize
      << " bytes."
      << std::endl;
  }

  return true;
}

// Use the information in the main packet to get the source files
// into the correct order and determine their filenames
bool Par2Repairer::CreateSourceFileList(void)
{
  // For each FileId entry in the main packet
  for (u32 filenumber=0; filenumber<mainpacket->TotalFileCount(); filenumber++)
  {
    const MD5Hash &fileid = mainpacket->FileId(filenumber);

    // Look up the fileid in the source file map
    std::map<MD5Hash, Par2RepairerSourceFile*>::iterator sfmi = sourcefilemap.find(fileid);
    Par2RepairerSourceFile *sourcefile = (sfmi == sourcefilemap.end()) ? 0 :sfmi->second;

    if (sourcefile)
    {
      sourcefile->ComputeTargetFileName(sout, serr, noiselevel, basepath);

      // Need actual filesize on disk for mt-progress line
      sourcefile->SetDiskFileSize();
    }

    sourcefiles.push_back(sourcefile);
  }

  return true;
}

// Determine the total number of DataBlocks for the recoverable source files
// The allocate the DataBlocks and assign them to each source file
bool Par2Repairer::AllocateSourceBlocks(void)
{
  sourceblockcount = 0;

  u32 filenumber = 0;
  std::vector<Par2RepairerSourceFile*>::iterator sf = sourcefiles.begin();

  // For each recoverable source file
  while (filenumber < mainpacket->RecoverableFileCount() && sf != sourcefiles.end())
  {
    // Do we have a source file
    Par2RepairerSourceFile *sourcefile = *sf;
    if (sourcefile)
    {
      u32 blockcount = sourcefile->BlockCount();
      if (blockcount > ((u32)~0) - sourceblockcount)
      {
        serr << "Too many source blocks in recovery set." << std::endl;
        return false;
      }

      sourceblockcount += blockcount;
    }
    else
    {
      // No details for this source file so we don't know what the
      // total number of source blocks is
      //      sourceblockcount = 0;
      //      break;
    }

    ++sf;
    ++filenumber;
  }

  // Did we determine the total number of source blocks
  if (sourceblockcount > 0)
  {
    // Yes.

    // Allocate all of the Source and Target DataBlocks (which will be used
    // to read and write data to disk).

    sourceblocks.resize(sourceblockcount);
    targetblocks.resize(sourceblockcount);

    // Which DataBlocks will be allocated first
    std::vector<DataBlock>::iterator sourceblock = sourceblocks.begin();
    std::vector<DataBlock>::iterator targetblock = targetblocks.begin();

    u64 totalsize = 0;
    u32 blocknumber = 0;

    filenumber = 0;
    sf = sourcefiles.begin();

    while (filenumber < mainpacket->RecoverableFileCount() && sf != sourcefiles.end())
    {
      Par2RepairerSourceFile *sourcefile = *sf;

      if (sourcefile)
      {
        totalsize += sourcefile->GetDescriptionPacket()->FileSize();
        u32 blockcount = sourcefile->BlockCount();

        // Allocate the source and target DataBlocks to the sourcefile
        sourcefile->SetBlocks(blocknumber, blockcount, sourceblock, targetblock, blocksize);

        blocknumber++;

        sourceblock += blockcount;
        targetblock += blockcount;
      }

      ++sf;
      ++filenumber;
    }

    blocksallocated = true;

    if (noiselevel > nlQuiet)
    {
      sout << "There are a total of "
        << sourceblockcount
        << " data blocks.\n"
           "The total size of the data files is "
        << totalsize
        << " bytes."
        << std::endl;
    }
  }

  return true;
}

// Create a verification hash table for all files for which we have not
// found a complete version of the file and for which we have
// a verification packet
bool Par2Repairer::PrepareVerificationHashTable(void)
{
  if (noiselevel >= nlDebug)
    sout << "[DEBUG] Prepare verification hashtable" << std::endl;

  // Choose a size for the hash table
  verificationhashtable.SetLimit(sourceblockcount);

  // Will any files be block verifiable
  blockverifiable = false;

  // For each source file
  std::vector<Par2RepairerSourceFile*>::iterator sf = sourcefiles.begin();
  while (sf != sourcefiles.end())
  {
    // Get the source file
    Par2RepairerSourceFile *sourcefile = *sf;

    if (sourcefile)
    {
      // Do we have a verification packet
      if (0 != sourcefile->GetVerificationPacket())
      {
        // Yes. Load the verification entries into the hash table
        verificationhashtable.Load(sourcefile, blocksize);

        blockverifiable = true;
      }
      else
      {
        // No. We can only check the whole file
        unverifiablesourcefiles.push_back(sourcefile);
      }
    }

    ++sf;
  }

  return true;
}

// Compute the table for the sliding CRC computation
bool Par2Repairer::ComputeWindowTable(void)
{
  if (noiselevel >= nlDebug)
    sout << "[DEBUG] compute window table" << std::endl;

  if (blockverifiable)
  {
    GenerateWindowTable(blocksize, windowtable);
  }

  return true;
}

static bool SortSourceFilesByFileName(Par2RepairerSourceFile *low,
                                      Par2RepairerSourceFile *high)
{
  return low->TargetFileName() < high->TargetFileName();
}

u32 Par2Repairer::EffectiveFileThreads(u64 total_bytes, u64 max_file_size, size_t file_count) const
{
  u32 threads = Par2Repairer::GetFileThreads();
  if (auto_filethreads)
  {
    if (iomode == ioSequential)
    {
      if (total_bytes >= 32ULL * 1024 * 1024 || max_file_size >= 16ULL * 1024 * 1024)
        threads = std::min<u32>(threads, (file_count <= 2) ? 1 : 2);
    }
    else if (iomode == ioAuto &&
             (total_bytes >= 2048ULL * 1024 * 1024 || max_file_size >= 512ULL * 1024 * 1024))
    {
      threads = std::min<u32>(threads, 6);
    }
  }
  return threads;
}

// Attempt to verify all of the source files
bool Par2Repairer::VerifySourceFiles(const std::string& basepath, std::vector<std::string>& extrafiles)
{
  if (noiselevel > nlQuiet)
  {
    sout << "\nVerifying source files:\n";
    if (noiselevel >= nlNoisy)
    {
      sout << "Data hash method: " << hasherInput_methodName() << "\n"
        "MD5/CRC32 method: " << md5crc_methodName() << '\n';
    }
    sout << std::endl;
  }

  std::atomic<bool> finalresult(true);

  // Created a sorted list of the source files and verify them in that
  // order rather than the order they are in the main packet.
  std::vector<Par2RepairerSourceFile*> sortedfiles;

  u32 filenumber = 0;
  std::vector<Par2RepairerSourceFile*>::iterator sf = sourcefiles.begin();

  u64 mttotalsize = 0;
  u64 max_file_size = 0;

  while (sf != sourcefiles.end())
  {
    // Do we have a source file
    Par2RepairerSourceFile *sourcefile = *sf;
    if (sourcefile)
    {
      sortedfiles.push_back(sourcefile);
      // Total filesizes for mt-progress line
      const u64 fsz = sourcefile->DiskFileSize();
      mttotalsize += fsz;
      if (fsz > max_file_size)
        max_file_size = fsz;
     }
    else
    {
      // Was this one of the recoverable files
      if (filenumber < mainpacket->RecoverableFileCount())
      {
        serr << "No details available for recoverable file number " << filenumber+1 << ".\nRecovery will not be possible." << std::endl;

        // Set error but let verification of other files continue
        finalresult.store(false, std::memory_order_relaxed);
      }
      else
      {
        serr << "No details available for non-recoverable file number " << filenumber - mainpacket->RecoverableFileCount() + 1 << std::endl;
      }
    }

    ++sf;
  }

  u32 verify_filethreads = EffectiveFileThreads(mttotalsize, max_file_size, sortedfiles.size());

  if (iomode != ioSequential && verify_filethreads > 1)
  {
    const u64 sort_threshold = std::max<u64>(blocksize, 16ULL * 1024 * 1024);
    std::sort(sortedfiles.begin(), sortedfiles.end(),
      [sort_threshold](Par2RepairerSourceFile *low, Par2RepairerSourceFile *high) {
        const u64 ls = low->DiskFileSize();
        const u64 hs = high->DiskFileSize();
        const bool l_big = ls >= sort_threshold;
        const bool h_big = hs >= sort_threshold;
        if (l_big != h_big)
          return l_big;
        if (l_big)
          return (ls != hs) ? (ls > hs) : SortSourceFilesByFileName(low, high);
        return SortSourceFilesByFileName(low, high);
      });
  }
  else
  {
    std::sort(sortedfiles.begin(), sortedfiles.end(), SortSourceFilesByFileName);
  }
  MTProgressMeter<u64> progress(sout, "Scanning: ", mttotalsize, output_lock);

  std::mutex dfm_lock, xfiles_lock;
  scan_allow_helper = enableprefetch && (sortedfiles.size() <= 2);

  auto verify_single_file = [&, this](Par2RepairerSourceFile* const& sortedfile) {
    // Do we have a source file
    Par2RepairerSourceFile *sourcefile = sortedfile;

    // What filename does the file use
    const std::string& file = sourcefile->TargetFileName();
    const std::string& name = DiskFile::SplitRelativeFilename(file, basepath);
    const std::string& target_pathname = DiskFile::GetCanonicalPathname(file);

    if (noiselevel >= nlDebug)
    {
      std::lock_guard<std::mutex> lock(output_lock);
      sout << "[DEBUG] VerifySourceFiles ----\n"
        "[DEBUG] file: " << file << "\n"
        "[DEBUG] name: " << name << "\n"
        "[DEBUG] targ: " << target_pathname << std::endl;
    }

    // if the target file is in the list of extra files, we remove it
    // from the extra files.
    {
      std::lock_guard<std::mutex> lock(xfiles_lock);
      std::vector<std::string>::iterator it = extrafiles.begin();
      for (; it != extrafiles.end(); ++it)
      {
	const std::string& e = *it;
	const std::string& extra_pathname = e;
	if (!extra_pathname.compare(target_pathname))
	{
	  extrafiles.erase(it);
	  break;
	}
      }
    }

    // Check to see if we have already used this file
    dfm_lock.lock();
    bool b = diskFileMap.Find(file) != 0;
    dfm_lock.unlock();
    if (b)
    {
      finalresult.store(false, std::memory_order_relaxed);

      // The file has already been used!
      std::lock_guard<std::mutex> lock(output_lock);
      serr << "Source file " << name << " is a duplicate." << std::endl;
    }
    else
    {
      DiskFile *diskfile = new DiskFile(sout, serr, output_lock);

      // Does the target file exist
      if (diskfile->Open(file))
      {
        // Yes. Record that fact.
        sourcefile->SetTargetExists(true);

        // Remember that the DiskFile is the target file
        sourcefile->SetTargetFile(diskfile);

        // Remember that we have processed this file
        dfm_lock.lock();
        bool success = diskFileMap.Insert(diskfile);
        dfm_lock.unlock();
        assert(success);
        // Do the actual verification
        if (!VerifyDataFile(diskfile, sourcefile, basepath, progress))
          finalresult.store(false, std::memory_order_relaxed);

        // We have finished with the file for now
        diskfile->Close();
      }
      else
      {
        // The file does not exist.
        delete diskfile;

        if (noiselevel > nlSilent)
        {
          std::lock_guard<std::mutex> lock(output_lock);
          sout << "Target: \"" << name << "\" - missing." << std::endl;
        }
      }
    }
  };

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
  // When blocksize is large and many source files fit within a single block,
  // batch their zero-padded block MD5 computations across MD5Multi SIMD lanes
  // so trailing zero-padding is hashed at multi-buffer SIMD throughput without
  // allocating 2*blocksize buffers per file.
  std::vector<Par2RepairerSourceFile*> smallfiles;
  std::vector<Par2RepairerSourceFile*> regularfiles;
  if (blockverifiable && blocksize >= 256 * 1024 && noiselevel < nlDebug)
  {
    smallfiles.reserve(sortedfiles.size());
    regularfiles.reserve(sortedfiles.size());
    for (Par2RepairerSourceFile *sfile : sortedfiles)
    {
      const DescriptionPacket *desc = sfile->GetDescriptionPacket();
      const VerificationPacket *verif = sfile->GetVerificationPacket();
      if (desc != 0 && verif != 0 && sfile->BlockCount() == 1 &&
          sfile->DiskFileSize() > 0 && sfile->DiskFileSize() == desc->FileSize() &&
          sfile->DiskFileSize() <= blocksize)
      {
        smallfiles.push_back(sfile);
      }
      else
      {
        regularfiles.push_back(sfile);
      }
    }
  }

  if (smallfiles.size() >= 4)
  {
    struct VerifyWorkItem
    {
      bool is_batch;
      Par2RepairerSourceFile *single;
      std::vector<Par2RepairerSourceFile*> batch;
    };
    std::vector<VerifyWorkItem> workitems;
    workitems.reserve(regularfiles.size() + (smallfiles.size() + 31) / 32);

    for (Par2RepairerSourceFile *sfile : regularfiles)
    {
      VerifyWorkItem item;
      item.is_batch = false;
      item.single = sfile;
      workitems.push_back(std::move(item));
    }

    const size_t kSmallBatchSize = 32;
    for (size_t i = 0; i < smallfiles.size(); i += kSmallBatchSize)
    {
      VerifyWorkItem item;
      item.is_batch = true;
      item.single = nullptr;
      size_t end = std::min(smallfiles.size(), i + kSmallBatchSize);
      item.batch.assign(smallfiles.begin() + i, smallfiles.begin() + end);
      workitems.push_back(std::move(item));
    }

    foreach_parallel<VerifyWorkItem>(workitems, verify_filethreads, [&, this](const VerifyWorkItem& item) {
      if (!item.is_batch)
      {
        verify_single_file(item.single);
        return;
      }

      struct SmallLane
      {
        Par2RepairerSourceFile *sourcefile;
        DiskFile *diskfile;
        std::string name;
        u64 filesize;
        MD5Single file_md5;
        MD5Hash hash16k;
        u32 crc;
        bool read_ok;
      };

      std::vector<SmallLane> lanes;
      lanes.reserve(item.batch.size());

      for (Par2RepairerSourceFile *sourcefile : item.batch)
      {
        const std::string& file = sourcefile->TargetFileName();
        std::string name = DiskFile::SplitRelativeFilename(file, basepath);
        std::string target_pathname = DiskFile::GetCanonicalPathname(file);

        {
          std::lock_guard<std::mutex> lock(xfiles_lock);
          for (auto it = extrafiles.begin(); it != extrafiles.end(); ++it)
          {
            if (!it->compare(target_pathname))
            {
              extrafiles.erase(it);
              break;
            }
          }
        }

        dfm_lock.lock();
        bool dup_file = diskFileMap.Find(file) != 0;
        dfm_lock.unlock();
        if (dup_file)
        {
          finalresult.store(false, std::memory_order_relaxed);
          std::lock_guard<std::mutex> lock(output_lock);
          serr << "Source file " << name << " is a duplicate." << std::endl;
          continue;
        }

        DiskFile *diskfile = new DiskFile(sout, serr, output_lock);
        if (!diskfile->Open(file))
        {
          delete diskfile;
          if (noiselevel > nlSilent)
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "Target: \"" << name << "\" - missing." << std::endl;
          }
          continue;
        }

        sourcefile->SetTargetExists(true);
        sourcefile->SetTargetFile(diskfile);
        dfm_lock.lock();
        bool success = diskFileMap.Insert(diskfile);
        dfm_lock.unlock();
        assert(success);
        (void)success;

        if (diskfile->FileSize() != sourcefile->GetDescriptionPacket()->FileSize() ||
            diskfile->FileSize() == 0 || diskfile->FileSize() > blocksize)
        {
          if (!VerifyDataFile(diskfile, sourcefile, basepath, progress))
            finalresult.store(false, std::memory_order_relaxed);
          diskfile->Close();
          continue;
        }

        SmallLane lane;
        lane.sourcefile = sourcefile;
        lane.diskfile = diskfile;
        lane.name = std::move(name);
        lane.filesize = diskfile->FileSize();
        lane.crc = 0;
        lane.read_ok = true;
        lanes.push_back(std::move(lane));
      }

      if (lanes.empty())
        return;

      const size_t kSliceSize = 65536;
      alignas(64) static const unsigned char zero_slice[kSliceSize] = {};
      std::vector<const void*> ptrs(lanes.size());
      MD5Multi md5multi((int)lanes.size());

      u64 total_lane_bytes = 0;
      for (const SmallLane &lane : lanes)
        total_lane_bytes += lane.filesize;

      const bool preload_seq = (total_lane_bytes <= 32ULL * 1024 * 1024);
      if (preload_seq)
      {
        std::unique_ptr<char[]> batch_buf(new char[(size_t)std::max<u64>(1, total_lane_bytes)]);
        std::vector<u64> lane_offsets(lanes.size(), 0);
        u64 write_off = 0;

        for (size_t i = 0; i < lanes.size(); ++i)
        {
          SmallLane &lane = lanes[i];
          lane_offsets[i] = write_off;
          char *dst = batch_buf.get() + write_off;
          if (!lane.diskfile->Read(0, dst, (size_t)lane.filesize))
          {
            lane.read_ok = false;
          }
          else
          {
            lane.file_md5.update(dst, (size_t)lane.filesize);
            MD5Single ctx16k;
            ctx16k.update(dst, std::min<size_t>(16384, (size_t)lane.filesize));
            ctx16k.end(lane.hash16k.hash);
            lane.crc = CRC32_Calc(dst, (size_t)lane.filesize);
          }
          lane.diskfile->Close();
          write_off += lane.filesize;
        }

        std::unique_ptr<char[]> tail_buf(new char[lanes.size() * kSliceSize]);
        for (u64 offset = 0; offset < blocksize; offset += kSliceSize)
        {
          size_t step = (size_t)std::min<u64>(kSliceSize, blocksize - offset);
          for (size_t i = 0; i < lanes.size(); ++i)
          {
            SmallLane &lane = lanes[i];
            if (!lane.read_ok || offset >= lane.filesize)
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
      }
      else
      {
        std::unique_ptr<char[]> slice_buf(new char[lanes.size() * kSliceSize]);
        for (u64 offset = 0; offset < blocksize; offset += kSliceSize)
        {
          size_t step = (size_t)std::min<u64>(kSliceSize, blocksize - offset);
          for (size_t i = 0; i < lanes.size(); ++i)
          {
            SmallLane &lane = lanes[i];
            if (!lane.read_ok || offset >= lane.filesize)
            {
              ptrs[i] = zero_slice;
              continue;
            }

            size_t to_read = (size_t)std::min<u64>(step, lane.filesize - offset);
            char *dst = &slice_buf[i * kSliceSize];
            if (!lane.diskfile->Read(offset, dst, to_read))
            {
              lane.read_ok = false;
              ptrs[i] = zero_slice;
              lane.diskfile->Close();
              continue;
            }

            lane.file_md5.update(dst, to_read);
            if (offset == 0)
            {
              MD5Single ctx16k;
              ctx16k.update(dst, std::min<size_t>(16384, to_read));
              ctx16k.end(lane.hash16k.hash);
            }
            lane.crc = CRCUpdateBlock(lane.crc, to_read) ^ CRC32_Calc(dst, to_read);

            if (offset + to_read >= lane.filesize)
              lane.diskfile->Close();

            if (to_read < step)
              memset(dst + to_read, 0, step - to_read);
            ptrs[i] = dst;
          }
          md5multi.update(ptrs.data(), step);
        }
      }
      md5multi.end();

      for (size_t i = 0; i < lanes.size(); ++i)
      {
        SmallLane &lane = lanes[i];
        if (!lane.read_ok)
        {
          finalresult.store(false, std::memory_order_relaxed);
          lane.diskfile->Close();
          continue;
        }

        MD5Hash hashfull;
        lane.file_md5.end(hashfull.hash);
        if (lane.filesize < 16384)
          lane.hash16k = hashfull;

        u32 block_crc = lane.crc;
        if (lane.filesize < blocksize)
          block_crc = ~CRCUpdateBlock(~block_crc, blocksize - lane.filesize);

        MD5Hash block_md5;
        md5multi.get1((unsigned)i, block_md5.hash);

        const DescriptionPacket *desc = lane.sourcefile->GetDescriptionPacket();
        bool dup = false;
        const VerificationHashEntry *entry = nullptr;
        if (lane.hash16k == desc->Hash16k() && hashfull == desc->HashFull())
        {
          entry = verificationhashtable.FindMatch(nullptr, lane.sourcefile, lane.diskfile, 0,
                                                  lane.filesize, lane.filesize < blocksize,
                                                  block_crc, block_md5, dup);
        }

        if (entry != nullptr && entry->SourceFile() == lane.sourcefile &&
            entry->FirstBlock() && entry->Next() == nullptr)
        {
          if (blocksallocated)
            entry->SetBlock(lane.diskfile, 0);
          lane.sourcefile->SetCompleteFile(lane.diskfile);
          if (noiselevel > nlQuiet)
            progress.Add(lane.filesize);
          if (noiselevel > nlSilent)
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "Target: \"" << lane.name << "\" - found." << std::endl;
          }
        }
        else
        {
          if (!lane.diskfile->IsOpen() && !lane.diskfile->Open())
          {
            finalresult.store(false, std::memory_order_relaxed);
          }
          else if (!VerifyDataFile(lane.diskfile, lane.sourcefile, basepath, progress))
            finalresult.store(false, std::memory_order_relaxed);
        }

        lane.diskfile->Close();
      }
    });
  }
  else
#endif
  {
    // Start verifying the files
    foreach_parallel<Par2RepairerSourceFile*>(sortedfiles, verify_filethreads, verify_single_file);
  }

  // Find out how much data we have found
  UpdateVerificationResults();

  return finalresult.load(std::memory_order_relaxed);
}

// Scan any extra files specified on the command line
bool Par2Repairer::VerifyExtraFiles(const std::vector<std::string> &extrafiles, const std::string &basepath, const bool renameonly)
{
  if (noiselevel > nlQuiet)
    sout << "\nScanning extra files:\n" << std::endl;

  if (completefilecount < mainpacket->RecoverableFileCount())
  {
    // Total size of extra files for mt-progress line
    u64 mttotalextrasize = 0;
    for (size_t i=0; i<extrafiles.size(); ++i)
      mttotalextrasize += DiskFile::GetFileSize(extrafiles[i]);

    MTProgressMeter<u64> progress(sout, "Scanning: ", mttotalextrasize, output_lock);

    std::mutex dfm_lock;
    scan_allow_helper = (extrafiles.size() <= 2);
    foreach_parallel<std::string>(extrafiles, Par2Repairer::GetFileThreads(), [&, this](const std::string& extrafile) {
      std::string filename = extrafile;

      // If the filename does not include ".par2" we are interested in it.
      if (std::string::npos == filename.find(".par2") &&
          std::string::npos == filename.find(".PAR2"))
      {
        filename = DiskFile::GetCanonicalPathname(filename);

        // Has this file already been dealt with
        dfm_lock.lock();
        bool b = diskFileMap.Find(filename) == 0;
        dfm_lock.unlock();
        if (b)
        {
          DiskFile *diskfile = new DiskFile(sout, serr, output_lock);

          // Does the file exist
          if (!diskfile->Open(filename))
          {
            delete diskfile;
            return;
          }

          // Remember that we have processed this file
          dfm_lock.lock();
          bool success = diskFileMap.Insert(diskfile);
          dfm_lock.unlock();
          assert(success);

          // Do the actual verification
          VerifyDataFile(diskfile, 0, basepath, progress, renameonly);
          // Ignore errors

          // We have finished with the file for now
          diskfile->Close();
        }
      }
    });
  }
  // Find out how much data we have found
  UpdateVerificationResults();

  return true;
}

// Attempt to match the data in the DiskFile with the source file
bool Par2Repairer::VerifyDataFile(DiskFile *diskfile, Par2RepairerSourceFile *sourcefile, const std::string &basepath, MTProgressMeter<u64> &progress, const bool renameonly)
{
  MatchType matchtype; // What type of match was made
  MD5Hash hashfull;    // The MD5 Hash of the whole file
  MD5Hash hash16k;     // The MD5 Hash of the files 16k of the file

  // Are there any files that can be verified at the block level
  if (blockverifiable)
  {
    u32 count;

    // Scan the file at the block level.

    if (!ScanDataFile(diskfile,   // [in]      The file to scan
                      basepath,
                      progress,
                      renameonly, // [in]      Only look for perfect matches
                      sourcefile, // [in/out]  Modified in the match is for another source file
                      matchtype,  // [out]
                      hashfull,   // [out]
                      hash16k,    // [out]
                      count))     // [out]
      return false;

    switch (matchtype)
    {
      case eNoMatch:
        // No data was found at all.

        // Continue to next test.
        break;
      case ePartialMatch:
        {
          // We found some data.

          // Return them.
          return true;
        }
        break;
      case eFullMatch:
        {
          // We found a perfect match.

          sourcefile->SetCompleteFile(diskfile);

          // Return the match
          return true;
        }
        break;
    }
  }

  // We did not find a match for any blocks of data within the file, but if
  // there are any files for which we did not have a verification packet
  // we can try a simple match of the hash for the whole file.

  // Are there any files that cannot be verified at the block level
  if (!unverifiablesourcefiles.empty())
  {
    // Would we have already computed the file hashes
    if (!blockverifiable)
    {
      u64 filesize = diskfile->FileSize();

      size_t buffersize = 1024*1024;
      if (buffersize > std::min(blocksize, filesize))
        buffersize = (size_t)std::min(blocksize, filesize);

      char *buffer = new char[buffersize];

      u64 offset = 0;

      MD5Context context;

      while (offset < filesize)
      {
        size_t want = (size_t)std::min((u64)buffersize, filesize-offset);

        if (!diskfile->Read(offset, buffer, want))
        {
          delete [] buffer;
          return false;
        }

        // Will the newly read data reach the 16k boundary
        if (offset < 16384 && offset + want >= 16384)
        {
          context.Update(buffer, (size_t)(16384-offset));

          // Compute the 16k hash
          MD5Context temp = context;
          temp.Final(hash16k);

          // Is there more data
          if (offset + want > 16384)
          {
            context.Update(&buffer[16384-offset], (size_t)(offset+want)-16384);
          }
        }
        else
        {
          context.Update(buffer, want);
        }

        offset += want;
      }

      // Compute the file hash
      MD5Hash hashfull;
      context.Final(hashfull);

      // If we did not have 16k of data, then the 16k hash
      // is the same as the full hash
      if (filesize < 16384)
      {
        hash16k = hashfull;
      }
    }

    std::list<Par2RepairerSourceFile*>::iterator sf = unverifiablesourcefiles.begin();

    // Compare the hash values of each source file for a match
    while (sf != unverifiablesourcefiles.end())
    {
      sourcefile = *sf;

      // Does the file match
      if (sourcefile->GetCompleteFile() == 0 &&
          diskfile->FileSize() == sourcefile->GetDescriptionPacket()->FileSize() &&
          hash16k == sourcefile->GetDescriptionPacket()->Hash16k() &&
          hashfull == sourcefile->GetDescriptionPacket()->HashFull())
      {
        if (noiselevel > nlSilent)
        {
          std::lock_guard<std::mutex> lock(output_lock);
          sout << diskfile->FileName() << " is a perfect match for " << sourcefile->GetDescriptionPacket()->FileName() << std::endl;
        }
        // Record that we have a perfect match for this source file
        sourcefile->SetCompleteFile(diskfile);

        if (blocksallocated)
        {
          // Allocate all of the DataBlocks for the source file to the DiskFile

          u64 offset = 0;
          u64 filesize = sourcefile->GetDescriptionPacket()->FileSize();

          std::vector<DataBlock>::iterator sb = sourcefile->SourceBlocks();

          while (offset < filesize)
          {
            DataBlock &datablock = *sb;

            datablock.SetLocation(diskfile, offset);
            datablock.SetLength(std::min(blocksize, filesize-offset));

            offset += blocksize;
            ++sb;
          }
        }

        // Return the match
        return true;
      }

      ++sf;
    }
  }

  return true;
}

// Perform a sliding window scan of the DiskFile looking for blocks of data that
// might belong to any of the source files (for which a verification packet was
// available). If a block of data might be from more than one source file, prefer
// the one specified by the "sourcefile" parameter. If the first data block
// found is for a different source file then "sourcefile" is changed accordingly.
bool Par2Repairer::ScanDataFile(DiskFile                *diskfile,    // [in]
                                std::string             basepath,     // [in]
                                MTProgressMeter<u64>    &progress,    // [in]
                                const bool              renameonly,   // [in]
                                Par2RepairerSourceFile* &sourcefile,  // [in/out]
                                MatchType               &matchtype,   // [out]
                                MD5Hash                 &hashfull,    // [out]
                                MD5Hash                 &hash16k,     // [out]
                                u32                     &count)       // [out]
{
  // Remember which file we wanted to match
  Par2RepairerSourceFile *originalsourcefile = sourcefile;

  std::string name;
  DiskFile::SplitRelativeFilename(diskfile->FileName(), basepath, name);

  // Is the file empty
  if (originalsourcefile != 0 && originalsourcefile->GetTargetExists())
  {
    // don't check size if target was found
  }
  else if (diskfile->FileSize() == 0)
  {
    // If the file is empty, then just return
    if (noiselevel > nlSilent)
    {
      std::lock_guard<std::mutex> lock(output_lock);
      sout << "File: \"" << name << "\" - empty." << std::endl;
    }
    return true;
  }

  std::string shortname;
  if (name.size() > 56)
  {
    shortname = name.substr(0, 28) + "..." + name.substr(name.size()-28);
  }
  else
  {
    shortname = name;
  }

  // Assume we will make a perfect match for the file
  matchtype = eFullMatch;

  // How many matches have we had
  count = 0;

  // How many blocks have already been found
  u32 duplicatecount = 0;

  // Have we found data blocks in this file that belong to more than one target file
  bool multipletargets = false;

  // Which block do we expect to find first
  const VerificationHashEntry *nextentry = 0;

  // How far will we scan the file (1 byte at a time)
  // before skipping ahead looking for the next block
  u64 scandistance = std::min(skipleaway<<1, blocksize);

  // Distance to skip forward if we don't find a block
  u64 scanskip = skipdata ? blocksize - scandistance : 0;

  // Assume with are half way through scanning
  u64 scanoffset = scandistance >> 1;

  // Total number of bytes that were skipped whilst scanning
  u64 skippeddata = 0;

  // Offset of last data that was found
  u64 lastmatchoffset = 0;

  u64 oldoffset = 0;
  u64 printprogress = 0;

  if (noiselevel > nlQuiet)
  {
    std::lock_guard<std::mutex> lock(output_lock);
    sout << "Opening: \"" << shortname << "\"" << std::endl;
  }

  const u64 filesize = diskfile->FileSize();
  if (filesize > 0 && blocksize >= 4096)
  {
    // Phase 1: aligned-block scan with large contiguous reads.
    // Preserves full-file MD5 + block verification throughput even on damaged
    // files, and avoids allocating 2*blocksize buffers for intact/aligned files.
    const u64 num_blocks = (filesize + blocksize - 1) / blocksize;
    std::vector<const VerificationHashEntry*> matched(num_blocks, nullptr);

    auto record_aligned_block = [&](u64 blk_idx, u64 offset, u64 blklen, u32 crc, const MD5Hash &hash) -> bool {
      if (nextentry != 0 && nextentry->Next() == 0 &&
          nextentry->GetDataBlock()->GetLength() < blklen)
      {
        matchtype = ePartialMatch;
        if (renameonly)
          return true;
        nextentry = 0;
        return false;
      }

      bool duplicate = false;
      const VerificationHashEntry *currententry =
        verificationhashtable.FindMatch(nextentry, sourcefile, diskfile, offset,
                                        blklen, blklen < blocksize, crc, hash, duplicate);
      if (currententry != 0)
      {
        if (count == 0)
        {
          sourcefile = currententry->SourceFile();
          if (!currententry->FirstBlock() || offset != 0)
          {
            matchtype = ePartialMatch;
            if (renameonly)
              return true;
          }
        }
        else
        {
          if (currententry != nextentry)
          {
            matchtype = ePartialMatch;
            if (renameonly)
              return true;
          }
          if (sourcefile != currententry->SourceFile())
          {
            multipletargets = true;
          }
        }

        if (blocksallocated)
        {
          currententry->SetBlock(diskfile, offset);
        }

        matched[blk_idx] = currententry;
        count++;
        nextentry = currententry->Next();
      }
      else
      {
        matchtype = ePartialMatch;
        if (renameonly)
          return true;
        nextentry = 0;
      }
      return false;
    };

    bool early_rename_exit = false;
    struct ScanHelperBudgetGuard
    {
      std::atomic<u32> *counter;
      bool acquired;
      ScanHelperBudgetGuard(std::atomic<u32> *c, bool want, u32 limit)
      : counter(c), acquired(false)
      {
        if (want)
        {
          u32 cur = counter->load(std::memory_order_relaxed);
          while (cur < limit &&
                 !counter->compare_exchange_weak(cur, cur + 1, std::memory_order_acq_rel))
          {
          }
          acquired = (cur < limit);
        }
      }
      ~ScanHelperBudgetGuard()
      {
        if (acquired)
          counter->fetch_sub(1, std::memory_order_release);
      }
    };

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
    const bool want_small_helper =
      enableprefetch &&
      (blocksize <= 2 * 1024 * 1024) &&
      (num_blocks >= 8) &&
      (effective_nthreads >= 2) &&
      (scan_allow_helper || (filesize >= 256ULL * 1024 * 1024 && effective_nthreads >= 4));
    ScanHelperBudgetGuard small_helper_guard(
      &active_scan_helpers, want_small_helper && !scan_allow_helper, 2);
    const bool use_helper_thread =
      want_small_helper && (scan_allow_helper || small_helper_guard.acquired);
#else
    const bool use_helper_thread = false;
#endif

    const bool want_large_pipeline =
      enableprefetch &&
      !use_helper_thread &&
      (filesize >= 32ULL * 1024 * 1024) &&
      (effective_nthreads >= 2);
    const u32 max_large_readers = (iomode == ioSequential) ? 1 : 4;
    ScanHelperBudgetGuard large_helper_guard(
      &active_scan_helpers, want_large_pipeline && !scan_allow_helper, max_large_readers);
    const bool use_large_pipeline =
      want_large_pipeline && (scan_allow_helper || large_helper_guard.acquired);

#ifdef PARPAR_ENABLE_HASHER_MULTIMD5
    if (use_helper_thread)
    {
      const size_t batch_blocks = (size_t)std::min<u64>(
        num_blocks, std::max<u64>(8, std::min<u64>(32, (8 * 1024 * 1024) / blocksize)));
      const size_t buf_bytes = batch_blocks * (size_t)blocksize;
      std::unique_ptr<char[]> bufs[2];
      bufs[0].reset(new char[buf_bytes]);
      bufs[1].reset(new char[buf_bytes]);

      std::vector<u32> batch_crcs(batch_blocks);
      std::vector<MD5Hash> batch_hashes(batch_blocks);

      auto read_batch = [&](u64 start_blk, char *dst, size_t &out_cnt, u64 &out_valid_bytes) -> bool {
        out_cnt = (size_t)std::min<u64>(batch_blocks, num_blocks - start_blk);
        u64 start_off = start_blk * blocksize;
        out_valid_bytes = std::min<u64>((u64)out_cnt * blocksize, filesize - start_off);
        if (!diskfile->Read(start_off, dst, (size_t)out_valid_bytes))
          return false;
        u64 padded_bytes = (u64)out_cnt * blocksize;
        if (out_valid_bytes < padded_bytes)
          memset(dst + out_valid_bytes, 0, (size_t)(padded_bytes - out_valid_bytes));
        return true;
      };

      std::mutex job_mtx;
      std::condition_variable job_cv;
      bool has_work = false;
      bool work_done = false;
      bool stop_worker = false;
      int job_cur_slot = 0;
      size_t job_cur_cnt = 0;
      bool job_has_next = false;
      u64 job_next_start_blk = 0;
      int job_next_slot = 1;
      size_t job_next_cnt = 0;
      u64 job_next_valid_bytes = 0;
      bool job_next_read_ok = true;

      std::thread helper([&]() {
        MD5Multi md5multi_full((int)batch_blocks);
        std::vector<const void*> ptrs(batch_blocks);
        while (true)
        {
          int cur_slot;
          size_t cur_cnt;
          bool has_next;
          u64 next_start_blk;
          int next_slot;
          {
            std::unique_lock<std::mutex> lk(job_mtx);
            job_cv.wait(lk, [&]() { return has_work || stop_worker; });
            if (stop_worker && !has_work)
              break;
            cur_slot = job_cur_slot;
            cur_cnt = job_cur_cnt;
            has_next = job_has_next;
            next_start_blk = job_next_start_blk;
            next_slot = job_next_slot;
          }

          const char *base = bufs[cur_slot].get();
          for (size_t i = 0; i < cur_cnt; ++i)
          {
            const char *p = base + i * (size_t)blocksize;
            batch_crcs[i] = CRC32_Calc(p, (size_t)blocksize);
            ptrs[i] = p;
          }

          if (cur_cnt == batch_blocks)
          {
            md5multi_full.reset();
            md5multi_full.update(ptrs.data(), (size_t)blocksize);
            md5multi_full.end();
            for (size_t i = 0; i < cur_cnt; ++i)
              md5multi_full.get1((unsigned)i, batch_hashes[i].hash);
          }
          else if (cur_cnt >= 4)
          {
            MD5Multi md5m((int)cur_cnt);
            md5m.update(ptrs.data(), (size_t)blocksize);
            md5m.end();
            for (size_t i = 0; i < cur_cnt; ++i)
              md5m.get1((unsigned)i, batch_hashes[i].hash);
          }
          else
          {
            for (size_t i = 0; i < cur_cnt; ++i)
            {
              MD5Single s;
              s.update(ptrs[i], (size_t)blocksize);
              s.end(batch_hashes[i].hash);
            }
          }

          size_t ncnt = 0;
          u64 nvalid = 0;
          bool nread_ok = true;
          if (has_next)
            nread_ok = read_batch(next_start_blk, bufs[next_slot].get(), ncnt, nvalid);

          {
            std::lock_guard<std::mutex> lk(job_mtx);
            job_next_cnt = ncnt;
            job_next_valid_bytes = nvalid;
            job_next_read_ok = nread_ok;
            has_work = false;
            work_done = true;
          }
          job_cv.notify_one();
        }
      });

      struct HelperJoinGuard
      {
        std::mutex &mtx;
        std::condition_variable &cv;
        bool &stop;
        std::thread &th;
        ~HelperJoinGuard()
        {
          {
            std::lock_guard<std::mutex> lk(mtx);
            stop = true;
          }
          cv.notify_one();
          if (th.joinable())
            th.join();
        }
      } helper_guard{job_mtx, job_cv, stop_worker, helper};

      size_t cur_cnt = 0;
      u64 cur_valid_bytes = 0;
      if (!read_batch(0, bufs[0].get(), cur_cnt, cur_valid_bytes))
        return false;

      int cur_slot = 0;
      MD5Single ctxfull;
      MD5Single ctx16k;
      u64 hashed16k = 0;

      for (u64 b = 0; b < num_blocks; b += batch_blocks)
      {
        const bool has_next = (b + batch_blocks < num_blocks);
        const int next_slot = 1 - cur_slot;
        {
          std::lock_guard<std::mutex> lk(job_mtx);
          job_cur_slot = cur_slot;
          job_cur_cnt = cur_cnt;
          job_has_next = has_next;
          job_next_start_blk = b + batch_blocks;
          job_next_slot = next_slot;
          work_done = false;
          has_work = true;
        }
        job_cv.notify_one();

        const char *cur_ptr = bufs[cur_slot].get();
        if (hashed16k < 16384)
        {
          size_t take16k = (size_t)std::min<u64>(16384 - hashed16k, cur_valid_bytes);
          ctx16k.update(cur_ptr, take16k);
          hashed16k += take16k;
        }
        ctxfull.update(cur_ptr, (size_t)cur_valid_bytes);

        {
          std::unique_lock<std::mutex> lk(job_mtx);
          job_cv.wait(lk, [&]() { return work_done; });
        }

        for (size_t i = 0; i < cur_cnt; ++i)
        {
          u64 blk_idx = b + i;
          u64 blk_off = blk_idx * blocksize;
          u64 blk_len = std::min<u64>(blocksize, filesize - blk_off);
          if (record_aligned_block(blk_idx, blk_off, blk_len, batch_crcs[i], batch_hashes[i]))
          {
            early_rename_exit = true;
            break;
          }
        }
        if (early_rename_exit)
          break;

        if (noiselevel > nlQuiet)
          progress.Add(cur_valid_bytes);

        if (has_next)
        {
          if (!job_next_read_ok)
            return false;
          cur_slot = next_slot;
          cur_cnt = job_next_cnt;
          cur_valid_bytes = job_next_valid_bytes;
        }
      }

      if (early_rename_exit)
        return true;

      ctxfull.end(hashfull.hash);
      if (filesize < 16384)
        hash16k = hashfull;
      else
        ctx16k.end(hash16k.hash);
    }
    else
#endif
    if (use_large_pipeline)
    {
      // Two-stage streaming pipeline: overlap sequential 2 MiB disk reads in
      // reader_th with single-pass HasherInput (md5x2 + CRC32) across a 6 MiB
      // ring buffer. Keeps working set L3-resident and halves hashing CPU time.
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
          const size_t slot = (size_t)(s % kNumSlots);
          char *dst = ring_mem.get() + slot * slice_size;
          if (!diskfile->Read(offset, dst, want))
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

      struct HasherGuard
      {
        IHasherInput *h;
        ~HasherGuard() { if (h) h->destroy(); }
      } hguard{HasherInput_Create()};
      IHasherInput *hasher = hguard.h;

      MD5Single ctx16k;
      u64 hashed16k = 0;
      u64 cur_blk = 0;
      u64 in_blk_pos = 0;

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
        const size_t chunk = slot_len[slot];

        if (hashed16k < 16384)
        {
          size_t take16k = (size_t)std::min<u64>(16384 - hashed16k, chunk);
          ctx16k.update(src, take16k);
          hashed16k += take16k;
        }

        size_t pos = 0;
        while (pos < chunk)
        {
          u64 cur_blk_off = cur_blk * blocksize;
          u64 cur_blk_len = std::min<u64>(blocksize, filesize - cur_blk_off);
          size_t take = (size_t)std::min<u64>(chunk - pos, cur_blk_len - in_blk_pos);
          hasher->update(src + pos, take);
          pos += take;
          in_blk_pos += take;

          if (in_blk_pos == cur_blk_len)
          {
            MD5Hash blkhash;
            u32 blkcrc = HasherGetBlock(hasher, blkhash, (size_t)(blocksize - cur_blk_len));
            if (record_aligned_block(cur_blk, cur_blk_off, cur_blk_len, blkcrc, blkhash))
            {
              early_rename_exit = true;
              break;
            }
            if (noiselevel > nlQuiet)
              progress.Add(cur_blk_len);
            cur_blk++;
            in_blk_pos = 0;
          }
        }

        {
          std::lock_guard<std::mutex> lk(p_mtx);
          retired_count = s + 1;
        }
        p_cv.notify_all();

        if (early_rename_exit)
          break;
      }

      if (early_rename_exit)
        return true;

      hasher->end(hashfull.hash);
      if (filesize < 16384)
        hash16k = hashfull;
      else
        ctx16k.end(hash16k.hash);
    }
    else
    {
      // Single-threaded streaming Phase 1 using an L2/L3-sized read buffer
      // (uninitialized to avoid page faults and mmap/munmap churn across parallel
      // file workers) and HasherInput (md5x2 + crc32) across all aligned blocks.
      const size_t target_readbuf = (blocksize >= 1024 * 1024) ? (1024 * 1024) : (256 * 1024);
      const size_t readbuf_size = (size_t)std::min<u64>(target_readbuf, filesize);
      std::unique_ptr<char[]> readbuf(new char[readbuf_size]);

      struct HasherGuard
      {
        IHasherInput *h;
        ~HasherGuard() { if (h) h->destroy(); }
      } hguard{HasherInput_Create()};
      IHasherInput *hasher = hguard.h;

      MD5Single ctx16k;
      u64 hashed16k = 0;
      u64 read_off = 0;
      u64 cur_blk = 0;
      u64 in_blk_pos = 0;

      while (read_off < filesize)
      {
        size_t chunk = (size_t)std::min<u64>(readbuf_size, filesize - read_off);
        if (!diskfile->Read(read_off, readbuf.get(), chunk))
          return false;

        if (hashed16k < 16384)
        {
          size_t take16k = (size_t)std::min<u64>(16384 - hashed16k, chunk);
          ctx16k.update(readbuf.get(), take16k);
          hashed16k += take16k;
        }

        size_t pos = 0;
        while (pos < chunk)
        {
          u64 cur_blk_off = cur_blk * blocksize;
          u64 cur_blk_len = std::min<u64>(blocksize, filesize - cur_blk_off);
          size_t take = (size_t)std::min<u64>(chunk - pos, cur_blk_len - in_blk_pos);
          hasher->update(readbuf.get() + pos, take);
          pos += take;
          in_blk_pos += take;

          if (in_blk_pos == cur_blk_len)
          {
            MD5Hash blkhash;
            u32 blkcrc = HasherGetBlock(hasher, blkhash, (size_t)(blocksize - cur_blk_len));
            if (record_aligned_block(cur_blk, cur_blk_off, cur_blk_len, blkcrc, blkhash))
            {
              early_rename_exit = true;
              break;
            }
            if (noiselevel > nlQuiet)
              progress.Add(cur_blk_len);
            cur_blk++;
            in_blk_pos = 0;
          }
        }
        if (early_rename_exit)
          break;
        read_off += chunk;
      }

      if (early_rename_exit)
        return true;

      hasher->end(hashfull.hash);
      if (filesize < 16384)
        hash16k = hashfull;
      else
        ctx16k.end(hash16k.hash);
    }

    // Phase 2: targeted rolling-CRC scan over non-trivial unmatched gaps.
    // Interior 1-block gaps bounded by a matched aligned block on the right
    // cannot contain a non-overlapping full block and are skipped in O(1).
    if (!renameonly && count < num_blocks)
    {
      std::unique_ptr<FileCheckSummer> gap_scanner;
      u64 g = 0;
      while (g < num_blocks)
      {
        if (matched[g] != nullptr)
        {
          ++g;
          continue;
        }
        u64 g_start = g;
        while (g < num_blocks && matched[g] == nullptr)
          ++g;
        u64 g_end = g;

        bool prev_expects_short_last =
          (g_start > 0 && matched[g_start - 1] != nullptr &&
           matched[g_start - 1]->Next() != nullptr &&
           matched[g_start - 1]->Next()->Next() == nullptr &&
           matched[g_start - 1]->Next()->GetDataBlock()->GetLength() < blocksize);

        if (g_end - g_start == 1 && g_end < num_blocks &&
            matched[g_end] != nullptr && !prev_expects_short_last)
        {
          continue;
        }

        u64 gap_start_byte = g_start * blocksize;
        u64 gap_end_byte = (g_end < num_blocks) ? (g_end * blocksize) : filesize;
        u64 start_pos = prev_expects_short_last ? gap_start_byte : (gap_start_byte + 1);
        const VerificationHashEntry *gap_nextentry =
          prev_expects_short_last ? matched[g_start - 1]->Next() : nullptr;

        if (g_end < num_blocks)
        {
          if (start_pos + blocksize > gap_end_byte)
            continue;
        }
        else
        {
          if (start_pos >= filesize)
            continue;
        }

        if (!gap_scanner)
          gap_scanner.reset(new FileCheckSummer(diskfile, blocksize, windowtable));

        if (!gap_scanner->StartAt(start_pos, gap_end_byte, true))
          return false;

        u64 gap_scanoffset = scandistance >> 1;
        while (g_end < num_blocks
                 ? (gap_scanner->Offset() + blocksize <= gap_end_byte)
                 : (gap_scanner->Offset() < filesize))
        {
          bool duplicate = false;
          const VerificationHashEntry *currententry =
            verificationhashtable.FindMatch(gap_nextentry, sourcefile, *gap_scanner, duplicate);
          if (currententry != 0)
          {
            if (count == 0)
            {
              sourcefile = currententry->SourceFile();
              matchtype = ePartialMatch;
            }
            else if (sourcefile != currententry->SourceFile())
            {
              multipletargets = true;
            }

            if (blocksallocated)
            {
              currententry->SetBlock(diskfile, gap_scanner->Offset());
            }

            count++;
            gap_nextentry = currententry->Next();

            if (!gap_scanner->Jump(currententry->GetDataBlock()->GetLength()))
              return false;

            gap_scanoffset = scandistance >> 1;
          }
          else
          {
            gap_nextentry = 0;
            if (!gap_scanner->Step())
              return false;

            u64 skipfrom = gap_scanner->Offset();
            if (scanskip > 0 && ++gap_scanoffset >= scandistance && skipfrom < gap_end_byte)
            {
              if (!gap_scanner->Jump(scanskip))
                return false;
              skippeddata += gap_scanner->Offset() - skipfrom;
              gap_scanoffset = 0;
            }
          }
        }
      }
    }
  }
  else
  {
    // Small blocksize or empty file: use direct FileCheckSummer scan.
    FileCheckSummer filechecksummer(diskfile, blocksize, windowtable);
    if (!filechecksummer.Start())
      return false;

    // Whilst we have not reached the end of the file
    while (filechecksummer.Offset() < diskfile->FileSize())
    {
      if (noiselevel > nlQuiet)
      {
        // Update progress indicator
        printprogress += filechecksummer.Offset() - oldoffset;
        if (printprogress == blocksize || filechecksummer.ShortBlock())
        {
          progress.Add(printprogress);
          printprogress = 0;
        }
        oldoffset = filechecksummer.Offset();
      }

      // If we fail to find a match, it might be because it was a duplicate of a block
      // that we have already found.
      bool duplicate;

      // Look for a match
      const VerificationHashEntry *currententry = verificationhashtable.FindMatch(nextentry, sourcefile, filechecksummer, duplicate);

      // Did we find a match
      if (currententry != 0)
      {
        if (lastmatchoffset < filechecksummer.Offset() && noiselevel > nlNormal)
        {
          progress.PrintLine((std::ostringstream()
            << "No data found between offset " << lastmatchoffset
            << " and " << filechecksummer.Offset()).str());
        }

        // Is this the first match
        if (count == 0)
        {
          // Which source file was it
          sourcefile = currententry->SourceFile();

          // If the first match found was not actually the first block
          // for the source file, or it was not at the start of the
          // data file: then this is a partial match.
          if (!currententry->FirstBlock() || filechecksummer.Offset() != 0)
          {
            matchtype = ePartialMatch;

            // In rename-only mode, skip files that are not perfect matches
            if (renameonly)
            {
              return true;
            }
          }
        }
        else
        {
          // If the match found is not the one which was expected
          // then this is a partial match

          if (currententry != nextentry)
          {
            matchtype = ePartialMatch;

            // In rename-only mode, skip files that are not perfect matches
            if (renameonly)
            {
              return true;
            }
          }

          // Is the match from a different source file
          if (sourcefile != currententry->SourceFile())
          {
            multipletargets = true;
          }
        }

        if (blocksallocated)
        {
          // Record the match
          currententry->SetBlock(diskfile, filechecksummer.Offset());
        }

        // Update the number of matches found
        count++;

        // What entry do we expect next
        nextentry = currententry->Next();

        // Advance to the next block
        if (!filechecksummer.Jump(currententry->GetDataBlock()->GetLength()))
          return false;

        // If the next match fails, assume we hare half way through scanning for the next block
        scanoffset = scandistance >> 1;

        // Update offset of last match
        lastmatchoffset = filechecksummer.Offset();
      }
      else
      {
        // This cannot be a perfect match
        matchtype = ePartialMatch;

        // In rename-only mode, skip files that are not perfect matches
        if (renameonly)
        {
          return true;
        }

        // Was this a duplicate match
        if (duplicate && false) // ignore duplicates
        {
          duplicatecount++;

          // What entry would we expect next
          nextentry = 0;

          // Advance one whole block
          if (!filechecksummer.Jump(blocksize))
            return false;
        }
        else
        {
          // What entry do we expect next
          nextentry = 0;

          if (!filechecksummer.Step())
            return false;

          u64 skipfrom = filechecksummer.Offset();

          // Have we scanned too far without finding a block?
          if (scanskip > 0
              && ++scanoffset >= scandistance
              && skipfrom < diskfile->FileSize())
          {
            // Skip forwards to where we think we might find more data
            if (!filechecksummer.Jump(scanskip))
              return false;

            // Update the count of skipped data
            skippeddata += filechecksummer.Offset() - skipfrom;

            // Reset scan offset to 0
            scanoffset = 0;
          }
        }
      }
    }

    if (noiselevel > nlQuiet)
    {
      if (filechecksummer.Offset() == diskfile->FileSize())
        progress.Add(filechecksummer.Offset() - oldoffset);
    }

    if (lastmatchoffset < filechecksummer.Offset() && noiselevel > nlNormal)
    {
      progress.PrintLine((std::ostringstream()
        << "No data found between offset " << lastmatchoffset
        << " and " << filechecksummer.Offset()).str());

    }

    // Get the Full and 16k hash values of the file
    filechecksummer.GetFileHashes(hashfull, hash16k);
  }

  if (noiselevel >= nlDebug)
  {
    std::ostringstream ss;
    if (duplicatecount > 0)
      ss << "[DEBUG] duplicates: " << duplicatecount << '\n';
    ss << "[DEBUG] matchcount: " << count << "\n"
      "[DEBUG] ----------------------";
    progress.PrintLine(ss.str());
  }

  // Did we make any matches at all
  if (count > 0)
  {
    // If this still might be a perfect match, check the
    // hashes, file size, and number of blocks to confirm.
    if (matchtype            != eFullMatch ||
        count                != sourcefile->GetVerificationPacket()->BlockCount() ||
        diskfile->FileSize() != sourcefile->GetDescriptionPacket()->FileSize() ||
        hashfull             != sourcefile->GetDescriptionPacket()->HashFull() ||
        hash16k              != sourcefile->GetDescriptionPacket()->Hash16k())
    {
      matchtype = ePartialMatch;

      if (noiselevel > nlSilent)
      {
        // Did we find data from multiple target files
        if (multipletargets)
        {
          // Were we scanning the target file or an extra file
          if (originalsourcefile != 0)
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "Target: \""
              << name
              << "\" - damaged, found "
              << count
              << " data blocks from several target files."
              << std::endl;
          }
          else
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "File: \""
              << name
              << "\" - found "
              << count
              << " data blocks from several target files."
              << std::endl;
          }
        }
        else
        {
          // Did we find data blocks that belong to the target file
          if (originalsourcefile == sourcefile)
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "Target: \""
              << name
              << "\" - damaged. Found "
              << count
              << " of "
              << sourcefile->GetVerificationPacket()->BlockCount()
              << " data blocks."
              << std::endl;
          }
          // Were we scanning the target file or an extra file
          else
          {
            std::string targetname;
            DiskFile::SplitRelativeFilename(sourcefile->TargetFileName(), basepath, targetname);

            if (originalsourcefile != 0)
            {
              std::lock_guard<std::mutex> lock(output_lock);
              sout << "Target: \""
                << name
                << "\" - damaged. Found "
                << count
                << " of "
                << sourcefile->GetVerificationPacket()->BlockCount()
                << " data blocks from \""
                << targetname
                << "\"."
                << std::endl;
            }
            else
            {
              std::lock_guard<std::mutex> lock(output_lock);
              sout << "File: \""
                << name
                << "\" - found "
                << count
                << " of "
                << sourcefile->GetVerificationPacket()->BlockCount()
                << " data blocks from \""
                << targetname
                << "\"."
                << std::endl;
            }
          }
        }

        if (skippeddata > 0)
        {
          std::lock_guard<std::mutex> lock(output_lock);
          sout << skippeddata << " bytes of data were skipped whilst scanning.\n"
            "If there are not enough blocks found to repair: try again "
            "with the -N option." << std::endl;
        }
      }
    }
    else
    {
      if (noiselevel > nlSilent)
      {
        // Did we match the target file
        if (originalsourcefile == sourcefile)
        {
          std::lock_guard<std::mutex> lock(output_lock);
          sout << "Target: \"" << name << "\" - found." << std::endl;
        }
        // Were we scanning the target file or an extra file
        else 
        {
          std::string targetname;
          DiskFile::SplitRelativeFilename(sourcefile->TargetFileName(), basepath, targetname);

          if (originalsourcefile != 0)
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "Target: \""
              << name
              << "\" - is a match for \""
              << targetname
              << "\"."
              << std::endl;
          }
          else
          {
            std::lock_guard<std::mutex> lock(output_lock);
            sout << "File: \""
              << name
              << "\" - is a match for \""
              << targetname
              << "\"."
              << std::endl;
          }
        }
      }
    }
  }
  else
  {
    matchtype = eNoMatch;

    if (noiselevel > nlSilent)
    {
      // We found not data, but did the file actually contain blocks we
      // had already found in other files.
      if (duplicatecount > 0)
      {
        std::lock_guard<std::mutex> lock(output_lock);
        sout << "File: \""
          << name
          << "\" - found "
          << duplicatecount
          << " duplicate data blocks."
          << std::endl;
      }
      else
      {
        std::lock_guard<std::mutex> lock(output_lock);
        sout << "File: \""
          << name
          << "\" - no data found."
          << std::endl;
      }

      if (skippeddata > 0)
      {
        std::lock_guard<std::mutex> lock(output_lock);
        sout << skippeddata << " bytes of data were skipped whilst scanning.\n"
          "If there are not enough blocks found to repair: try again "
          "with the -N option." << std::endl;
      }
    }
  }

  return true;
}

// Find out how much data we have found
void Par2Repairer::UpdateVerificationResults(void)
{
  availableblockcount = 0;
  missingblockcount = 0;

  completefilecount = 0;
  renamedfilecount = 0;
  damagedfilecount = 0;
  missingfilecount = 0;

  u32 filenumber = 0;
  std::vector<Par2RepairerSourceFile*>::iterator sf = sourcefiles.begin();

  // Check the recoverable files
  while (sf != sourcefiles.end() && filenumber < mainpacket->TotalFileCount())
  {
    Par2RepairerSourceFile *sourcefile = *sf;

    if (sourcefile)
    {
      // Was a perfect match for the file found
      if (sourcefile->GetCompleteFile() != 0)
      {
        // Is it the target file or a different one
        if (sourcefile->GetCompleteFile() == sourcefile->GetTargetFile())
        {
          completefilecount++;
        }
        else
        {
          renamedfilecount++;
        }

        availableblockcount += sourcefile->BlockCount();
      }
      else
      {
        // Count the number of blocks that have been found
        std::vector<DataBlock>::iterator sb = sourcefile->SourceBlocks();
        for (u32 blocknumber=0; blocknumber<sourcefile->BlockCount(); ++blocknumber, ++sb)
        {
          DataBlock &datablock = *sb;

          if (datablock.IsSet())
            availableblockcount++;
        }

        // Does the target file exist
        if (sourcefile->GetTargetExists())
        {
          damagedfilecount++;
        }
        else
        {
          missingfilecount++;
        }
      }
    }
    else
    {
      missingfilecount++;
    }

    ++filenumber;
    ++sf;
  }

  missingblockcount = sourceblockcount - availableblockcount;
}

// Check the verification results and report the results
bool Par2Repairer::CheckVerificationResults(void)
{
  // Is repair needed
  if (completefilecount < mainpacket->RecoverableFileCount() ||
      renamedfilecount > 0 ||
      damagedfilecount > 0 ||
      missingfilecount > 0)
  {
    if (noiselevel > nlSilent)
      sout << "Repair is required." << std::endl;
    if (noiselevel > nlQuiet)
    {
      if (renamedfilecount > 0) sout << renamedfilecount << " file(s) have the wrong name.\n";
      if (missingfilecount > 0) sout << missingfilecount << " file(s) are missing.\n";
      if (damagedfilecount > 0) sout << damagedfilecount << " file(s) exist but are damaged.\n";
      if (completefilecount > 0) sout << completefilecount << " file(s) are ok.\n";

      sout << "You have " << availableblockcount
        << " out of " << sourceblockcount
        << " data blocks available." << std::endl;
      if (recoverypacketmap.size() > 0)
        sout << "You have " << (u32)recoverypacketmap.size()
          << " recovery blocks available." << std::endl;
    }

    // Is repair possible
    if (recoverypacketmap.size() >= missingblockcount)
    {
      if (noiselevel > nlSilent)
        sout << "Repair is possible." << std::endl;

      if (noiselevel > nlQuiet)
      {
        if (recoverypacketmap.size() > missingblockcount)
          sout << "You have an excess of "
            << (u32)recoverypacketmap.size() - missingblockcount
            << " recovery blocks." << std::endl;

        if (missingblockcount > 0)
          sout << missingblockcount
            << " recovery blocks will be used to repair." << std::endl;
        else if (recoverypacketmap.size())
          sout << "None of the recovery blocks will be used for the repair." << std::endl;
      }

      return true;
    }
    else
    {
      if (noiselevel > nlSilent)
      {
        sout << "Repair is not possible.\n"
          "You need " << missingblockcount - recoverypacketmap.size()
          << " more recovery blocks to be able to repair." << std::endl;
      }

      return false;
    }
  }
  else
  {
    if (noiselevel > nlSilent)
      sout << "All files are correct, repair is not required." << std::endl;

    return true;
  }

  return true;
}

// Rename any damaged or missnamed target files.
bool Par2Repairer::RenameTargetFiles(void)
{
  u32 filenumber = 0;
  std::vector<Par2RepairerSourceFile*>::iterator sf = sourcefiles.begin();

  // Rename any damaged target files
  while (sf != sourcefiles.end() && filenumber < mainpacket->TotalFileCount())
  {
    Par2RepairerSourceFile *sourcefile = *sf;

    // If the target file exists but is not a complete version of the file
    if (sourcefile->GetTargetExists() &&
        sourcefile->GetTargetFile() != sourcefile->GetCompleteFile())
    {
      DiskFile *targetfile = sourcefile->GetTargetFile();

      // Rename it
      diskFileMap.Remove(targetfile);

      if (!targetfile->Rename())
        return false;

      backuplist.push_back(targetfile);

      bool success = diskFileMap.Insert(targetfile);
      assert(success);

      // We no longer have a target file
      sourcefile->SetTargetExists(false);
      sourcefile->SetTargetFile(0);
    }

    ++sf;
    ++filenumber;
  }

  filenumber = 0;
  sf = sourcefiles.begin();

  // Rename any missnamed but complete versions of the files
  while (sf != sourcefiles.end() && filenumber < mainpacket->TotalFileCount())
  {
    Par2RepairerSourceFile *sourcefile = *sf;

    // If there is no targetfile and there is a complete version
    if (sourcefile->GetTargetFile() == 0 &&
        sourcefile->GetCompleteFile() != 0)
    {
      DiskFile *targetfile = sourcefile->GetCompleteFile();

      // Rename it
      diskFileMap.Remove(targetfile);

      if (!targetfile->Rename(sourcefile->TargetFileName()))
        return false;

      bool success = diskFileMap.Insert(targetfile);
      assert(success);

      // This file is now the target file
      sourcefile->SetTargetExists(true);
      sourcefile->SetTargetFile(targetfile);

      // We have one more complete file
      completefilecount++;
    }

    ++sf;
    ++filenumber;
  }

  return true;
}

// Work out which files are being repaired, create them, and allocate
// target DataBlocks to them, and remember them for later verification.
bool Par2Repairer::CreateTargetFiles(void)
{
  u32 filenumber = 0;
  std::vector<Par2RepairerSourceFile*>::iterator sf = sourcefiles.begin();

  // Create any missing target files
  while (sf != sourcefiles.end() && filenumber < mainpacket->TotalFileCount())
  {
    Par2RepairerSourceFile *sourcefile = *sf;

    // If the file does not exist
    if (!sourcefile->GetTargetExists())
    {
      DiskFile *targetfile = new DiskFile(sout, serr, output_lock);
      std::string filename = sourcefile->TargetFileName();
      u64 filesize = sourcefile->GetDescriptionPacket()->FileSize();

      // Create the target file
      if (!targetfile->Create(filename, filesize))
      {
        delete targetfile;
        return false;
      }

      // This file is now the target file
      sourcefile->SetTargetExists(true);
      sourcefile->SetTargetFile(targetfile);

      // Remember this file
      bool success = diskFileMap.Insert(targetfile);
      assert(success);

      u64 offset = 0;
      std::vector<DataBlock>::iterator tb = sourcefile->TargetBlocks();

      // Allocate all of the target data blocks
      while (offset < filesize)
      {
        DataBlock &datablock = *tb;

        datablock.SetLocation(targetfile, offset);
        datablock.SetLength(std::min(blocksize, filesize-offset));

        offset += blocksize;
        ++tb;
      }

      // Add the file to the list of those that will need to be verified
      // once the repair has completed.
      verifylist.push_back(sourcefile);
    }

    ++sf;
    ++filenumber;
  }

  return true;
}

// Work out which data blocks are available, which need to be copied
// directly to the output, and which need to be recreated, and compute
// the appropriate Reed Solomon matrix.
bool Par2Repairer::ComputeRSmatrix(void)
{
  inputblocks.resize(sourceblockcount);   // The DataBlocks that will read from disk
  copyblocks.resize(availableblockcount); // Those DataBlocks which need to be copied
  outputblocks.resize(missingblockcount); // Those DataBlocks that will re recalculated

  std::vector<DataBlock*>::iterator inputblock  = inputblocks.begin();
  std::vector<DataBlock*>::iterator copyblock   = copyblocks.begin();
  std::vector<DataBlock*>::iterator outputblock = outputblocks.begin();

  // Build an array listing which source data blocks are present and which are missing
  std::vector<bool> present;
  present.resize(sourceblockcount);

  std::vector<DataBlock>::iterator sourceblock  = sourceblocks.begin();
  std::vector<DataBlock>::iterator targetblock  = targetblocks.begin();
  std::vector<bool>::iterator              pres = present.begin();

  // Iterate through all source blocks for all files
  while (sourceblock != sourceblocks.end())
  {
    // Was this block found
    if (sourceblock->IsSet())
    {
      //// Open the file the block was found in.
      //if (!sourceblock->Open())
      //  return false;

      // Record that the block was found
      *pres = true;

      // Add the block to the list of those which will be read
      // as input (and which might also need to be copied).
      *inputblock = &*sourceblock;
      *copyblock = &*targetblock;

      ++inputblock;
      ++copyblock;
    }
    else
    {
      // Record that the block was missing
      *pres = false;

      // Add the block to the list of those to be written
      *outputblock = &*targetblock;
      ++outputblock;
    }

    ++sourceblock;
    ++targetblock;
    ++pres;
  }

  // If we need to, compute and solve the RS matrix
  if (missingblockcount == 0)
    return true;

  // Create a list of available recovery exponents
  std::vector<u16> recindex;
  recindex.reserve(recoverypacketmap.size());
  for (auto rp = recoverypacketmap.begin(); rp != recoverypacketmap.end(); rp++)
    recindex.push_back(rp->first);

  // Set up progress display
  std::function<void(u16, u16)> progressfunc;
  std::unique_ptr<ProgressMeter<u32>> progress;
  bool progressStarted = false;
  if (noiselevel > nlQuiet)
  {
    sout << "Computing Reed Solomon matrix." << std::endl;
    progressfunc = [&](u16 done, u16 total) {
      if (done == 0)
      {
        if(progressStarted)
          sout << "Bad recovery block discarded and retrying RS matrix inversion." << std::endl;
        else
        {
          progressStarted = true;
          if (noiselevel >= nlNoisy)
          {
            sout << "Construction accel: " << rs.getPointMulMethodName()
              << "\nInversion method: " << Galois16Mul::methodToText((Galois16Methods)rs.regionMethod) << std::endl;
          }
        }
        sout << "Constructing: 0.0%\r" << std::flush;
        progress.reset(new ProgressMeter<u32>(sout, "Solving: ", total));
        return;
      }
      if (done == 1)
        sout << "Constructing: done." << std::endl;
      
      progress->Update(done-1);
    };
  }

  // Compute + solve RS matrix
  if (!rs.Compute(present, availableblockcount, recindex, progressfunc))
  {
    serr << "RS computation error (this may be fixable with more recovery blocks)." << std::endl;
    return false;
  }
  progress.reset(nullptr);

  if (noiselevel > nlQuiet)
    sout << "Solving: done." << std::endl;

  if (noiselevel >= nlDebug)
  {
    for (unsigned int row=0; row<missingblockcount; row++)
    {
      bool lastrow = row==missingblockcount-1;
      sout << ((row==0) ? "/"    : lastrow ? "\\"    : "|");
      for (unsigned int col=0; col<sourceblockcount; col++)
      {
        sout << " "
             << std::hex << std::setw(4) << std::setfill('0')
             << (unsigned int)rs.GetFactor(col, row);
      }
      sout << ((row==0) ? " \\"   : lastrow ? " /"    : " |");
      sout << std::endl;

      sout << std::dec << std::setw(0) << std::setfill(' ');
    }
  }

  // Start iterating through the selected recovery packets
  for (u16 exponent : recindex) {
    // Get the selected recovery packet
    RecoveryPacket* recoverypacket = recoverypacketmap.at(exponent);

    // Get the DataBlock from the recovery packet
    DataBlock *recoveryblock = recoverypacket->GetDataBlock();

    // Add the recovery block to the list of blocks that will be read
    *inputblock = recoveryblock;
    ++inputblock;
  }

  return true;
}

// Allocate memory buffers for reading and writing data to disk.
bool Par2Repairer::AllocateBuffers(size_t memorylimit)
{
  // We use intermediary buffers to transfer data with, so include those in the limit calculation
  u32 blockoverhead = NUM_TRANSFER_BUFFERS + std::min((u32)NUM_PARPAR_BUFFERS*2, sourceblockcount+1);

  // Would single pass processing use too much memory
  if (blocksize * (missingblockcount + blockoverhead) > memorylimit)
  {
    // Pick a size that is small enough
    chunksize = ~3 & (memorylimit / (missingblockcount + blockoverhead));
  }
  else
  {
    chunksize = (size_t)blocksize;
  }

  if (MAX_CHUNK_SIZE != 0 && chunksize > MAX_CHUNK_SIZE)
    chunksize = MAX_CHUNK_SIZE;

  if (noiselevel >= nlDebug)
    sout << "[DEBUG] Process chunk size: " << chunksize << std::endl;

  // Allocate buffer
  transferbuffer = new u8[(size_t)chunksize * NUM_TRANSFER_BUFFERS];

  if (transferbuffer == NULL)
  {
    serr << "Could not allocate buffer memory." << std::endl;
    return false;
  }

  return true;
}

// Read source data, process it through the RS matrix and write it to disk.
bool Par2Repairer::ProcessData(u64 blockoffset, size_t blocklength, ProgressMeter<u64> &progress)
{
  u64 totalwritten = 0;

  std::vector<DataBlock*>::iterator inputblock = inputblocks.begin();
  std::vector<DataBlock*>::iterator copyblock  = copyblocks.begin();
  u32                          inputindex = 0;

  DiskFile *lastopenfile = NULL;

  // Are there any blocks which need to be reconstructed
  if (missingblockcount > 0)
  {
    // For tracking input buffer availability
    std::future<void> bufferavail[NUM_TRANSFER_BUFFERS];
    u32 bufferindex = NUM_TRANSFER_BUFFERS - 1;
    // Set all input buffers to available
    for (i32 i = 0; i < NUM_TRANSFER_BUFFERS; i++)
    {
      std::promise<void> stub;
      bufferavail[i] = stub.get_future();
      stub.set_value();
    }

    // Clear existing output data in backend
    parpar.discardOutput();

    // Temporary storage for factors
    std::vector<u16> factors(missingblockcount);

    // Overlap large sequential input reads (>= 2 MiB) with copy/ParPar work across NUM_TRANSFER_BUFFERS.
    const bool use_input_prefetch = enableprefetch &&
                                    (blocklength >= 2 * 1024 * 1024) &&
                                    (sourceblockcount >= 4) &&
                                    (effective_nthreads >= 2);
    auto get_input_block = [this](u32 idx) -> DataBlock* { return inputblocks[idx]; };
    SequentialBlockPrefetch<decltype(get_input_block)> in_prefetch;
    if (use_input_prefetch)
    {
      in_prefetch.start(sourceblockcount, NUM_TRANSFER_BUFFERS, blockoffset, blocklength,
                        transferbuffer, chunksize, get_input_block);
    }

    // For each input block
    while (inputblock != inputblocks.end())
    {
      void *inputbuffer = NULL;
      if (use_input_prefetch)
      {
        if (!in_prefetch.wait_ready(inputindex))
          return false;
        bufferindex = inputindex % NUM_TRANSFER_BUFFERS;
        inputbuffer = (char*)transferbuffer + chunksize * bufferindex;
      }
      else
      {
        // Are we reading from a new file?
        if (lastopenfile != (*inputblock)->GetDiskFile())
        {
          // Close the last file
          if (lastopenfile != NULL)
          {
            lastopenfile->Close();
          }

          // Open the new file
          lastopenfile = (*inputblock)->GetDiskFile();
          if (!lastopenfile->Open())
          {
            return false;
          }
        }

        // Wait for next input buffer to become available
        bufferindex = (bufferindex + 1) % NUM_TRANSFER_BUFFERS;
        inputbuffer = (char*)transferbuffer + chunksize * bufferindex;
        bufferavail[bufferindex].get();

        // Read data from the current input block
        if (!(*inputblock)->ReadData(blockoffset, blocklength, inputbuffer))
          return false;
      }

      // Have we reached the last source data block
      if (copyblock != copyblocks.end())
      {
        // Does this block need to be copied to the target file
        if ((*copyblock)->IsSet())
        {
          size_t wrote;

          // Write the block back to disk in the new target file
          if (!(*copyblock)->WriteData(blockoffset, blocklength, inputbuffer, wrote))
            return false;

          totalwritten += wrote;
        }
        ++copyblock;
      }

      // Copy RS matrix column to send to backend
      for (u32 outputindex=0; outputindex<missingblockcount; outputindex++)
        factors[outputindex] = rs.GetFactor(inputindex, outputindex);
      // Wait for ParPar backend to be ready, if busy
      parpar.waitForAdd();
      // Send block to backend
      bufferavail[bufferindex] = parpar.addInput(inputbuffer, blocklength, factors.data());

      if (noiselevel > nlQuiet)
        progress.Add(blocklength);

      if (use_input_prefetch && inputindex >= (u32)(NUM_TRANSFER_BUFFERS - 2))
      {
        const u32 retire_blk = inputindex - (u32)(NUM_TRANSFER_BUFFERS - 2);
        bufferavail[retire_blk % NUM_TRANSFER_BUFFERS].get();
        in_prefetch.mark_retired(retire_blk + 1);
      }

      ++inputblock;
      ++inputindex;
    }

    // Flush backend
    parpar.endInput().get();
  }
  else
  {
    // Reconstruction is not required, we are just copying blocks between files

    // For each block that might need to be copied
    while (copyblock != copyblocks.end())
    {
      // Does this block need to be copied
      if ((*copyblock)->IsSet())
      {
        // Are we reading from a new file?
        if (lastopenfile != (*inputblock)->GetDiskFile())
        {
          // Close the last file
          if (lastopenfile != NULL)
          {
            lastopenfile->Close();
          }

          // Open the new file
          lastopenfile = (*inputblock)->GetDiskFile();
          if (!lastopenfile->Open())
          {
            return false;
          }
        }

        // Read data from the current input block
        if (!(*inputblock)->ReadData(blockoffset, blocklength, transferbuffer))
          return false;

        size_t wrote;
        if (!(*copyblock)->WriteData(blockoffset, blocklength, transferbuffer, wrote))
          return false;
        totalwritten += wrote;
      }

      if (noiselevel > nlQuiet)
        progress.Add(blocklength);

      ++copyblock;
      ++inputblock;
    }
  }

  // Close the last file
  if (lastopenfile != NULL)
  {
    lastopenfile->Close();
  }

  if (noiselevel > nlQuiet)
    sout << "Writing recovered data\r";

  if (missingblockcount > 0)
  {
    // For output, we only need two transfer buffers
    std::future<bool> outbufavail[2];
    // Prepare first output
    outbufavail[0] = parpar.getOutput(0, transferbuffer);

    // For each output block that has been recomputed
    std::vector<DataBlock*>::iterator outputblock = outputblocks.begin();
    for (u32 outputindex=0; outputindex<missingblockcount;outputindex++)
    {
      // Prepare next output
      u32 nextoutputindex = outputindex + 1;
      if (nextoutputindex < missingblockcount)
      {
        void *nextoutputbuffer = (char*)transferbuffer + chunksize * (nextoutputindex & 1);
        outbufavail[nextoutputindex & 1] = parpar.getOutput(nextoutputindex, nextoutputbuffer);
      }

      // Wait for current buffer to be available
      if (!outbufavail[outputindex & 1].get())
      {
        serr << "Internal checksum failure in block " << outputindex << std::endl;
        return false;
      }

      // Write the data to the target file
      void *outputbuffer = (char*)transferbuffer + chunksize * (outputindex & 1);
      size_t wrote;
      if (!(*outputblock)->WriteData(blockoffset, blocklength, outputbuffer, wrote))
        return false;
      totalwritten += wrote;

      ++outputblock;
    }
  }

  if (noiselevel > nlQuiet)
    sout << "Wrote " << totalwritten << " bytes to disk" << std::endl;

  return true;
}

// Verify that all of the reconstructed target files are now correct
bool Par2Repairer::VerifyTargetFiles(const std::string &basepath)
{
  std::atomic<bool> finalresult(true);

  // Verify the target files in alphabetical order
  std::sort(verifylist.begin(), verifylist.end(), SortSourceFilesByFileName);

  u64 mttotalsize = 0;
  u64 max_file_size = 0;

  for (size_t i=0; i<verifylist.size(); ++i)
  {
    if (verifylist[i])
    {
      const u64 fsz = verifylist[i]->GetDescriptionPacket()->FileSize();
      mttotalsize += fsz;
      if (fsz > max_file_size)
        max_file_size = fsz;
    }
  }
  MTProgressMeter<u64> progress(sout, "Scanning: ", mttotalsize, output_lock);

  const u32 verify_filethreads = EffectiveFileThreads(mttotalsize, max_file_size, verifylist.size());

  // Iterate through each file in the verification list
  scan_allow_helper = enableprefetch && (verifylist.size() <= 2);
  foreach_parallel<Par2RepairerSourceFile*>(verifylist, verify_filethreads, [&, this](Par2RepairerSourceFile* const& verifyfile) {
    Par2RepairerSourceFile *sourcefile = verifyfile;
    DiskFile *targetfile = sourcefile->GetTargetFile();

    // Close the file
    if (targetfile->IsOpen())
      targetfile->Close();

    // Mark all data blocks for the file as unknown
    std::vector<DataBlock>::iterator sb = sourcefile->SourceBlocks();
    for (u32 blocknumber=0; blocknumber<sourcefile->BlockCount(); blocknumber++)
    {
      sb->ClearLocation();
      ++sb;
    }

    // Say we don't have a complete version of the file
    sourcefile->SetCompleteFile(0);

    // Re-open the target file
    if (!targetfile->Open())
    {
      finalresult.store(false, std::memory_order_relaxed);
      return;
    }

    // Verify the file again
    if (!VerifyDataFile(targetfile, sourcefile, basepath, progress))
      finalresult.store(false, std::memory_order_relaxed);

    // Close the file again
    targetfile->Close();
  });

  // Find out how much data we have found
  UpdateVerificationResults();

  return finalresult.load(std::memory_order_relaxed);
}

// Delete all of the partly reconstructed files
bool Par2Repairer::DeleteIncompleteTargetFiles(void)
{
  std::vector<Par2RepairerSourceFile*>::iterator sf = verifylist.begin();

  // Iterate through each file in the verification list
  while (sf != verifylist.end())
  {
    Par2RepairerSourceFile *sourcefile = *sf;
    if (sourcefile->GetTargetExists())
    {
      DiskFile *targetfile = sourcefile->GetTargetFile();

      // Close and delete the file
      if (targetfile->IsOpen())
        targetfile->Close();
      targetfile->Delete();

      // Forget the file
      diskFileMap.Remove(targetfile);
      delete targetfile;

      // There is no target file
      sourcefile->SetTargetExists(false);
      sourcefile->SetTargetFile(0);
    }

    ++sf;
  }

  return true;
}

bool Par2Repairer::RemoveBackupFiles(void)
{
  std::vector<DiskFile*>::iterator bf = backuplist.begin();

  if (noiselevel > nlSilent
      && bf != backuplist.end())
  {
    sout << "\nPurge backup files." << std::endl;
  }

  // Iterate through each file in the backuplist
  while (bf != backuplist.end())
  {
    if (noiselevel > nlSilent)
    {
      std::string name;
      std::string path;
      DiskFile::SplitFilename((*bf)->FileName(), path, name);
      sout << "Remove \"" << name << "\"." << std::endl;
    }

    if ((*bf)->IsOpen())
      (*bf)->Close();
    (*bf)->Delete();

    ++bf;
  }

  return true;
}

bool Par2Repairer::RemoveParFiles(void)
{
  if (noiselevel > nlSilent
      && !par2list.empty())
  {
    sout << "\nPurge par files." << std::endl;
  }

  for (std::list<std::string>::const_iterator s=par2list.begin(); s!=par2list.end(); ++s)
  {
    DiskFile *diskfile = new DiskFile(sout, serr, output_lock);

    if (diskfile->Open(*s))
    {
      if (noiselevel > nlSilent)
      {
        std::string name;
        std::string path;
        DiskFile::SplitFilename((*s), path, name);
        sout << "Remove \"" << name << "\"." << std::endl;
      }

      if (diskfile->IsOpen())
        diskfile->Close();
      diskfile->Delete();
    }

    delete diskfile;
  }

  return true;
}
