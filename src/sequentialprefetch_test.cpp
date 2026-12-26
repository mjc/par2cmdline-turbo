//  This file is part of par2cmdline (a PAR 2.0 compatible file verification and
//  repair tool). See http://parchive.sourceforge.net for details of PAR 2.0.
//
//  Copyright (c) 2026 Michael Nightingale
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

#include <atomic>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

#include "libpar2internal.h"
#include "sequentialprefetch.h"

using namespace par2;

namespace
{

bool WriteFileBytes(const std::string &path, const std::vector<u8> &data)
{
  FILE *fp = fopen(path.c_str(), "wb");
  if (!fp)
    return false;
  const size_t wrote = fwrite(data.data(), 1, data.size(), fp);
  return fclose(fp) == 0 && wrote == data.size();
}

bool ReadFileBytes(const std::string &path, std::vector<u8> &out)
{
  FILE *fp = fopen(path.c_str(), "rb");
  if (!fp)
    return false;
  fseek(fp, 0, SEEK_END);
  const long size = ftell(fp);
  if (size < 0)
  {
    fclose(fp);
    return false;
  }
  fseek(fp, 0, SEEK_SET);
  out.resize((size_t)size);
  const size_t got = size > 0 ? fread(out.data(), 1, (size_t)size, fp) : 0;
  return fclose(fp) == 0 && got == (size_t)size;
}

void FillPattern(std::vector<u8> &buf, u32 seed)
{
  u32 state = seed;
  for (size_t i = 0; i < buf.size(); ++i)
  {
    state = state * 1664525u + 1013904223u;
    buf[i] = (u8)((state >> 16) & 0xffu);
  }
}

} // namespace

// Sequential prefetch across multiple files (closed and already-open) and ring
// wraparound preserves exact bytes and file open state.
int test1()
{
  const size_t blocklen = 4096;
  const u32 ring_size = 2;
  const std::string path_a = "prefetch_a.bin";
  const std::string path_b = "prefetch_b.bin";

  std::vector<u8> data_a(blocklen * 3);
  std::vector<u8> data_b(blocklen * 3);
  FillPattern(data_a, 101u);
  FillPattern(data_b, 202u);

  if (!WriteFileBytes(path_a, data_a) || !WriteFileBytes(path_b, data_b))
    return 1;

  DiskFile file_a;
  DiskFile file_b;
  if (!file_a.Open(path_a, data_a.size()))
    return 1;
  file_a.Close();

  // Leave file_b open to verify the reader does not reopen or close it
  if (!file_b.Open(path_b, data_b.size()))
    return 1;

  std::vector<DataBlock> blocks(6);
  for (u32 i = 0; i < 3; ++i)
  {
    blocks[i].SetLocation(&file_a, (u64)i * blocklen);
    blocks[i].SetLength(blocklen);
    blocks[i].SetFilesize(data_a.size());
  }
  for (u32 i = 0; i < 3; ++i)
  {
    blocks[3 + i].SetLocation(&file_b, (u64)i * blocklen);
    blocks[3 + i].SetLength(blocklen);
    blocks[3 + i].SetFilesize(data_b.size());
  }

  std::vector<u8> ring(blocklen * ring_size);
  SequentialBlockPrefetch prefetch;
  prefetch.start(
    (u32)blocks.size(),
    ring_size,
    0,
    blocklen,
    ring.data(),
    blocklen,
    [&blocks](u32 idx) -> DataBlock* {return &blocks[idx];});

  for (u32 i = 0; i < (u32)blocks.size(); ++i)
  {
    if (!prefetch.wait_ready(i))
    {
      std::cerr << "test1: wait_ready failed at block " << i << std::endl;
      return 1;
    }

    const u8 *slot = ring.data() + (i % ring_size) * blocklen;
    const u8 *expected = i < 3
      ? data_a.data() + (size_t)i * blocklen
      : data_b.data() + (size_t)(i - 3) * blocklen;
    if (memcmp(slot, expected, blocklen) != 0)
    {
      std::cerr << "test1: data mismatch at block " << i << std::endl;
      return 1;
    }

    prefetch.mark_retired(i + 1);
  }

  prefetch.stop_and_join();

  if (file_a.IsOpen())
  {
    std::cerr << "test1: reader left closed-input file open" << std::endl;
    return 1;
  }
  if (!file_b.IsOpen())
  {
    std::cerr << "test1: reader closed caller-opened file" << std::endl;
    return 1;
  }

  file_b.Close();
  std::remove(path_a.c_str());
  std::remove(path_b.c_str());
  return 0;
}

// Cancellation predicate stops the reader thread cleanly and reports cancelled.
int test2()
{
  const size_t blocklen = 4096;
  const std::string path = "prefetch_cancel.bin";
  std::vector<u8> data(blocklen * 4);
  FillPattern(data, 303u);
  if (!WriteFileBytes(path, data))
    return 1;

  DiskFile file;
  if (!file.Open(path, data.size()))
    return 1;
  file.Close();

  std::vector<DataBlock> blocks(4);
  for (u32 i = 0; i < 4; ++i)
  {
    blocks[i].SetLocation(&file, (u64)i * blocklen);
    blocks[i].SetLength(blocklen);
    blocks[i].SetFilesize(data.size());
  }

  std::atomic<bool> cancel(true);
  std::vector<u8> ring(blocklen * 2);
  SequentialBlockPrefetch prefetch;
  prefetch.start(
    4,
    2,
    0,
    blocklen,
    ring.data(),
    blocklen,
    [&blocks](u32 idx) -> DataBlock* {return &blocks[idx];},
    [&cancel]() -> bool {return cancel.load(std::memory_order_relaxed);});

  if (prefetch.wait_ready(0))
  {
    std::cerr << "test2: expected wait_ready to return false on cancel" << std::endl;
    return 1;
  }
  prefetch.stop_and_join();

  if (!prefetch.was_cancelled())
  {
    std::cerr << "test2: expected was_cancelled() to be true" << std::endl;
    return 1;
  }
  if (file.IsOpen())
  {
    std::cerr << "test2: reader left file open on cancel" << std::endl;
    return 1;
  }

  std::remove(path.c_str());
  return 0;
}

// Open failure fires callback, preserves earlier loaded blocks, and reports failure.
int test3()
{
  const size_t blocklen = 4096;
  const std::string good_path = "prefetch_good.bin";
  const std::string bad_path = "prefetch_missing_file.bin";
  std::remove(bad_path.c_str());

  std::vector<u8> data(blocklen);
  FillPattern(data, 404u);
  if (!WriteFileBytes(good_path, data))
    return 1;

  DiskFile good_file;
  if (!good_file.Open(good_path, data.size()))
    return 1;
  good_file.Close();

  DiskFile bad_file;
  // Set filename to a non-existent file without opening
  bad_file.Open(bad_path, blocklen);

  std::vector<DataBlock> blocks(2);
  blocks[0].SetLocation(&good_file, 0);
  blocks[0].SetLength(blocklen);
  blocks[0].SetFilesize(data.size());
  blocks[1].SetLocation(&bad_file, 0);
  blocks[1].SetLength(blocklen);
  blocks[1].SetFilesize(blocklen);

  std::atomic<int> open_failures(0);
  std::vector<u8> ring(blocklen * 2);
  SequentialBlockPrefetch prefetch;
  prefetch.start(
    2,
    2,
    0,
    blocklen,
    ring.data(),
    blocklen,
    [&blocks](u32 idx) -> DataBlock* {return &blocks[idx];},
    SequentialBlockPrefetch::NeverStop(),
    [&open_failures](DiskFile *) {open_failures.fetch_add(1);});

  if (!prefetch.wait_ready(0))
  {
    std::cerr << "test3: block 0 should remain readable before block 1 fails" << std::endl;
    return 1;
  }
  if (memcmp(ring.data(), data.data(), blocklen) != 0)
  {
    std::cerr << "test3: block 0 data mismatch" << std::endl;
    return 1;
  }
  if (prefetch.wait_ready(1))
  {
    std::cerr << "test3: expected block 1 to fail" << std::endl;
    return 1;
  }
  prefetch.stop_and_join();

  if (!prefetch.failed() || open_failures.load() != 1)
  {
    std::cerr << "test3: expected failed()==true and 1 open failure callback" << std::endl;
    return 1;
  }

  std::remove(good_path.c_str());
  return 0;
}

// stop_and_join unblocks a reader waiting on ring-slot retirement, and zero
// counts are safe no-ops.
int test4()
{
  const size_t blocklen = 1024;
  const std::string path = "prefetch_stop.bin";
  std::vector<u8> data(blocklen * 6);
  FillPattern(data, 505u);
  if (!WriteFileBytes(path, data))
    return 1;

  DiskFile file;
  if (!file.Open(path, data.size()))
    return 1;
  file.Close();

  std::vector<DataBlock> blocks(6);
  for (u32 i = 0; i < 6; ++i)
  {
    blocks[i].SetLocation(&file, (u64)i * blocklen);
    blocks[i].SetLength(blocklen);
    blocks[i].SetFilesize(data.size());
  }

  std::vector<u8> ring(blocklen * 2);
  SequentialBlockPrefetch prefetch;

  // No-op calls
  prefetch.start(0, 2, 0, blocklen, ring.data(), blocklen,
                 [&blocks](u32 idx) -> DataBlock* {return &blocks[idx];});
  prefetch.start(6, 0, 0, blocklen, ring.data(), blocklen,
                 [&blocks](u32 idx) -> DataBlock* {return &blocks[idx];});
  prefetch.stop_and_join();

  // Start with ring_size=2 and 6 blocks, wait for slot 0 and 1, then stop
  // without retiring so reader is blocked on cv.
  prefetch.start(6, 2, 0, blocklen, ring.data(), blocklen,
                 [&blocks](u32 idx) -> DataBlock* {return &blocks[idx];});
  if (!prefetch.wait_ready(0) || !prefetch.wait_ready(1))
  {
    std::cerr << "test4: initial ring fill failed" << std::endl;
    return 1;
  }

  prefetch.stop_and_join();
  prefetch.stop_and_join();

  if (file.IsOpen())
  {
    std::cerr << "test4: reader left file open after stop_and_join" << std::endl;
    return 1;
  }

  std::remove(path.c_str());
  return 0;
}

// End-to-end repair exercising Par2Repairer::ProcessData with >= 2 MiB blocks,
// >= 4 active source blocks, and >= 2 threads (both standard and in-place).
int test5()
{
  const size_t blocklen = 2u * 1024u * 1024u;
  const u32 blockcount = 6;
  const std::string datafile = "large_prefetch_data.bin";
  const std::string parfile = "large_prefetch_set.par2";
  const std::string backupfile = datafile + ".1";

  std::vector<u8> original(blocklen * blockcount);
  FillPattern(original, 606u);
  if (!WriteFileBytes(datafile, original))
    return 1;

  Par2Creator creator("");
  creator.SetSourceFiles({datafile});
  creator.SetBlockSize(blocklen);
  creator.SetRecoveryBlockCount(2);
  creator.SetRecoveryFileScheme(scUniform, 1);
  creator.SetThreadCounts(2, 1);
  if (creator.Create(parfile) != eSuccess)
  {
    std::cerr << "test5: Par2Creator::Create failed" << std::endl;
    return 1;
  }

  // Corrupt blocks 1 and 4
  std::vector<u8> damaged = original;
  memset(damaged.data() + blocklen * 1, 0xaa, blocklen);
  memset(damaged.data() + blocklen * 4, 0x55, blocklen);
  if (!WriteFileBytes(datafile, damaged))
    return 1;

  // Standard repair (writes rebuilt file and renames damaged one to .1)
  {
    Par2Verifier verifier("");
    verifier.SetThreadCounts(2, 1);
    if (verifier.AddPar2File(parfile) != eSuccess)
    {
      std::cerr << "test5: AddPar2File failed" << std::endl;
      return 1;
    }
    if (verifier.Verify() != eRepairPossible)
    {
      std::cerr << "test5: expected eRepairPossible" << std::endl;
      return 1;
    }
    if (verifier.Repair(true) != eSuccess)
    {
      std::cerr << "test5: standard Repair failed" << std::endl;
      return 1;
    }
  }

  std::vector<u8> repaired;
  if (!ReadFileBytes(datafile, repaired) || repaired != original)
  {
    std::cerr << "test5: standard repaired output mismatch" << std::endl;
    return 1;
  }

  // Re-corrupt and verify in-place repair with >= 2 MiB prefetch path
  std::remove(backupfile.c_str());
  if (!WriteFileBytes(datafile, damaged))
    return 1;

  {
    Par2Verifier verifier("");
    verifier.SetThreadCounts(2, 1);
    verifier.SetInPlaceRepair(true);
    if (verifier.AddPar2File(parfile) != eSuccess)
    {
      std::cerr << "test5: AddPar2File (in-place) failed" << std::endl;
      return 1;
    }
    if (verifier.Verify() != eRepairPossible)
    {
      std::cerr << "test5: expected eRepairPossible (in-place)" << std::endl;
      return 1;
    }
    if (verifier.Repair(true) != eSuccess)
    {
      std::cerr << "test5: in-place Repair failed" << std::endl;
      return 1;
    }
  }

  if (!ReadFileBytes(datafile, repaired) || repaired != original)
  {
    std::cerr << "test5: in-place repaired output mismatch" << std::endl;
    return 1;
  }

  // Clean up generated files
  std::remove(datafile.c_str());
  std::remove(backupfile.c_str());
  std::remove(parfile.c_str());
  auto parfiles = DiskFile::FindFiles(".", "large_prefetch_set*.par2", false);
  if (parfiles)
  {
    for (const std::string &f : *parfiles)
      std::remove(f.c_str());
  }
  return 0;
}

int main()
{
  if (test1()) { std::cerr << "FAILED: test1" << std::endl; return 1; }
  if (test2()) { std::cerr << "FAILED: test2" << std::endl; return 1; }
  if (test3()) { std::cerr << "FAILED: test3" << std::endl; return 1; }
  if (test4()) { std::cerr << "FAILED: test4" << std::endl; return 1; }
  if (test5()) { std::cerr << "FAILED: test5" << std::endl; return 1; }

  std::cout << "SUCCESS: sequentialprefetch_test complete." << std::endl;
  return 0;
}
