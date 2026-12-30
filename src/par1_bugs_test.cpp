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

#include <cerrno>
#include <cstddef>
#include <cstdio>
#include <cstring>
#include <exception>
#include <iostream>
#include <new>
#include <sstream>
#include <string>
#include <vector>

#ifdef _WIN32
#include <direct.h>
#include <process.h>
#else
#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

#include "libpar2internal.h"

using namespace par2;

static_assert(sizeof(PAR1FILEHEADER) == 96, "PAR1FILEHEADER must be 96 bytes");
static_assert(sizeof(PAR1FILEENTRY) == 56, "PAR1FILEENTRY fixed header must be 56 bytes");

static const size_t kMemoryLimit = 16 * 1024 * 1024;
static const u32 kFileVersion10 = 0x00010000;
static const u32 kProgramVersionSmartPar11 = 0x03000101;
static const u32 kProgramVersionOther = 0x01000000;

static void RemoveTree(const std::string &path)
{
#ifdef _WIN32
  std::unique_ptr<std::list<std::string>> files = DiskFile::FindFiles(path, "*", false);
  if (files)
  {
    for (const std::string &f : *files)
    {
      DiskFile df;
      if (df.Open(f))
      {
        df.Close();
        df.Delete();
      }
    }
  }
  _rmdir(path.c_str());
#else
  DIR *dir = opendir(path.c_str());
  if (!dir)
    return;

  struct dirent *entry = 0;
  while ((entry = readdir(dir)) != 0)
  {
    if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
      continue;

    std::string child = path + PATHSEP + entry->d_name;
    struct stat st;
    if (lstat(child.c_str(), &st) == 0 && S_ISDIR(st.st_mode))
    {
      RemoveTree(child);
    }
    else
    {
      unlink(child.c_str());
    }
  }

  closedir(dir);
  rmdir(path.c_str());
#endif
}

class TempDir
{
public:
  explicit TempDir(const char *tag) : path()
  {
#ifdef _WIN32
    char buf[256];
    std::snprintf(buf, sizeof(buf), "par1_bugs_%s_%d", tag, _getpid());
    if (_mkdir(buf) == 0)
      path = buf;
#else
    std::string tmpl = std::string("/tmp/par1_bugs_") + tag + "_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    if (mkdtemp(buf.data()) != 0)
      path = buf.data();
#endif
  }

  ~TempDir(void)
  {
    if (!path.empty())
      RemoveTree(path);
  }

  TempDir(const TempDir &) = delete;
  TempDir &operator=(const TempDir &) = delete;

  bool Valid(void) const { return !path.empty(); }
  const std::string &Path(void) const { return path; }
  std::string Join(const std::string &name) const { return path + PATHSEP + name; }

private:
  std::string path;
};

class Par1RepairerAccessor : public Par1Repairer
{
public:
  Par1RepairerAccessor(std::ostream &sout, std::ostream &serr, const Backends &backends)
    : Par1Repairer(sout, serr, nlSilent, 0, backends)
  {
  }

  static bool CallIsParFilename(const std::string &filename)
  {
    return Par1Repairer::IsParFilename(filename);
  }

  bool LoadOne(const std::string &parpath, size_t &out_sourcefiles, size_t &out_extrafiles)
  {
    std::string name;
    DiskFile::SplitFilename(parpath, searchpath, name);
    bool ok = LoadRecoveryFile(searchpath + name);
    out_sourcefiles = sourcefiles.size();
    out_extrafiles = extrafiles.size();
    return ok;
  }
};

static MD5Hash ComputeMD5(const void *data, size_t size)
{
  MD5Context ctx;
  if (size > 0)
    ctx.Update(data, size);
  MD5Hash hash;
  ctx.Final(hash);
  return hash;
}

static MD5Hash ComputeMD5(const std::vector<u8> &data)
{
  return ComputeMD5(data.empty() ? 0 : data.data(), data.size());
}

static MD5Hash FillHash(u8 value)
{
  MD5Hash h;
  memset(h.hash, value, sizeof(h.hash));
  return h;
}

static bool WriteBytes(const std::string &filename, const void *data, size_t size)
{
  DiskFile df;
  if (!df.Create(filename, size))
    return false;
  if (size > 0 && !df.Write(0, data, size))
  {
    df.Close();
    return false;
  }
  return df.Close();
}

static bool WriteBytes(const std::string &filename, const std::vector<u8> &data)
{
  return WriteBytes(filename, data.empty() ? 0 : data.data(), data.size());
}

static std::vector<u16> AsciiToUtf16(const std::string &s)
{
  std::vector<u16> out;
  out.reserve(s.size());
  for (char c : s)
    out.push_back(static_cast<u16>(static_cast<unsigned char>(c)));
  return out;
}

static std::vector<u8> MakePatternData(size_t size, u8 seed)
{
  std::vector<u8> data(size);
  u32 state = 0x13579bdfu ^ (static_cast<u32>(seed) * 2654435761u);
  for (size_t i = 0; i < size; ++i)
  {
    state = state * 1664525u + 1013904223u;
    data[i] = static_cast<u8>((state >> 24) ^ (i & 0xff));
  }
  return data;
}

static void AppendFileEntry(std::vector<u8> &filelist,
                            u64 status,
                            u64 filesize,
                            const MD5Hash &hashfull,
                            const MD5Hash &hash16k,
                            const std::vector<u16> &utf16name)
{
  u64 entrysize = sizeof(PAR1FILEENTRY) + utf16name.size() * sizeof(u16);
  size_t offset = filelist.size();
  filelist.resize(offset + static_cast<size_t>(entrysize), 0);

  PAR1FILEENTRY entry;
  entry.entrysize = entrysize;
  entry.status = status;
  entry.filesize = filesize;
  entry.hashfull = hashfull;
  entry.hash16k = hash16k;
  memcpy(filelist.data() + offset, &entry, sizeof(entry));

  for (size_t i = 0; i < utf16name.size(); ++i)
  {
    leu16 codeunit;
    codeunit = utf16name[i];
    memcpy(filelist.data() + offset + sizeof(PAR1FILEENTRY) + i * sizeof(u16),
           &codeunit,
           sizeof(codeunit));
  }
}

static std::vector<u8> BuildPar1Buffer(u32 programversion,
                                       u64 volumenumber,
                                       u64 numberoffiles,
                                       const std::vector<u8> &filelist,
                                       u64 dataoffset,
                                       u64 datasize,
                                       const std::vector<u8> &data,
                                       bool valid_controlhash = true)
{
  std::vector<u8> buf(sizeof(PAR1FILEHEADER) + filelist.size() + data.size(), 0);

  PAR1FILEHEADER header;
  memset(&header, 0, sizeof(header));
  header.magic = par1_magic;
  header.fileversion = kFileVersion10;
  header.programversion = programversion;
  header.sethash = ComputeMD5(filelist);
  header.volumenumber = volumenumber;
  header.numberoffiles = numberoffiles;
  header.filelistoffset = sizeof(PAR1FILEHEADER);
  header.filelistsize = filelist.size();
  header.dataoffset = dataoffset;
  header.datasize = datasize;

  memcpy(buf.data(), &header, sizeof(header));
  if (!filelist.empty())
    memcpy(buf.data() + sizeof(PAR1FILEHEADER), filelist.data(), filelist.size());
  if (!data.empty())
    memcpy(buf.data() + sizeof(PAR1FILEHEADER) + filelist.size(), data.data(), data.size());

  MD5Hash control = valid_controlhash
    ? ComputeMD5(buf.data() + offsetof(PAR1FILEHEADER, sethash),
                 buf.size() - offsetof(PAR1FILEHEADER, sethash))
    : FillHash(0xff);
  memcpy(buf.data() + offsetof(PAR1FILEHEADER, controlhash), &control, sizeof(control));

  return buf;
}

static std::vector<u8> BuildFileEntryBytes(u64 entrysize_override,
                                           u64 status,
                                           u64 filesize,
                                           const MD5Hash &hashfull,
                                           const MD5Hash &hash16k,
                                           const std::vector<u16> &utf16name)
{
  size_t allocsize = static_cast<size_t>(entrysize_override);
  size_t minsize = sizeof(PAR1FILEENTRY) + utf16name.size() * sizeof(u16);
  if (allocsize < minsize)
    allocsize = minsize;

  std::vector<u8> raw(allocsize, 0);
  PAR1FILEENTRY entry;
  entry.entrysize = entrysize_override;
  entry.status = status;
  entry.filesize = filesize;
  entry.hashfull = hashfull;
  entry.hash16k = hash16k;
  memcpy(raw.data(), &entry, sizeof(entry));

  for (size_t i = 0; i < utf16name.size(); ++i)
  {
    leu16 codeunit;
    codeunit = utf16name[i];
    memcpy(raw.data() + sizeof(PAR1FILEENTRY) + i * sizeof(u16),
           &codeunit,
           sizeof(codeunit));
  }
  return raw;
}

static Result RunPar1Repair(const std::string &parpath,
                            const std::vector<std::string> &extrafiles,
                            bool dorepair,
                            bool purgefiles)
{
  std::ostringstream sout;
  std::ostringstream serr;
  Backends backends;
  return par1repair(sout,
                    serr,
                    nlSilent,
                    kMemoryLimit,
                    1,
                    parpath,
                    extrafiles,
                    dorepair,
                    purgefiles,
                    0,
                    backends);
}

// Test 1: 64-bit wrap in dataoffset + datasize and blocksize * verifylist.size().
static bool test_offset_and_alloc_wrap(void)
{
  TempDir dir("wrap");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  const u64 kHuge = 0x8000000000000000ULL;
  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, 16, FillHash(0x11), FillHash(0x11), AsciiToUtf16("a"));
  AppendFileEntry(filelist, INPARITYVOLUME, 16, FillHash(0x22), FillHash(0x22), AsciiToUtf16("b"));
  AppendFileEntry(filelist, 0, kHuge, FillHash(0x33), FillHash(0x33), AsciiToUtf16("c"));

  // File size is 96 + 3 * 58 = 270 (0x10e); dataoffset + datasize wraps to 0x10e.
  const u64 expected_size = sizeof(PAR1FILEHEADER) + filelist.size();
  const u64 wrapped_offset = kHuge + expected_size;

  std::vector<u8> p01 = BuildPar1Buffer(kProgramVersionOther, 1, 3, filelist, wrapped_offset, kHuge, {});
  std::vector<u8> p02 = BuildPar1Buffer(kProgramVersionOther, 2, 3, filelist, wrapped_offset, kHuge, {});
  if (p01.size() != 270 || p02.size() != 270)
  {
    std::cout << "  unexpected fixture size: " << p01.size() << std::endl;
    return false;
  }

  std::string p01_path = dir.Join("set.p01");
  std::string p02_path = dir.Join("set.p02");
  if (!WriteBytes(p01_path, p01) || !WriteBytes(p02_path, p02))
  {
    std::cout << "  failed to write PAR1 fixtures" << std::endl;
    return false;
  }

  bool ok = true;
  Result verify_result = RunPar1Repair(p01_path, {}, false, false);
  if (verify_result != eRepairNotPossible)
  {
    std::cout << "  verify returned " << verify_result
              << " (expected " << eRepairNotPossible << ")" << std::endl;
    ok = false;
  }

  try
  {
    Result repair_result = RunPar1Repair(p01_path, {}, true, false);
    if (repair_result != eRepairNotPossible)
    {
      std::cout << "  repair returned " << repair_result
                << " (expected " << eRepairNotPossible << ")" << std::endl;
      ok = false;
    }
  }
  catch (const std::bad_alloc &)
  {
    std::cout << "  repair threw std::bad_alloc" << std::endl;
    ok = false;
  }
  catch (const std::exception &ex)
  {
    std::cout << "  repair threw std::exception: " << ex.what() << std::endl;
    ok = false;
  }

  return ok;
}

// Test 2: IsParFilename prefix match deletes unrelated files when purgefiles=true.
static bool test_is_par_filename_purge(void)
{
  bool ok = true;

  if (Par1RepairerAccessor::CallIsParFilename("important.part1"))
  {
    std::cout << "  IsParFilename(\"important.part1\") returned true (expected false)" << std::endl;
    ok = false;
  }

  TempDir dir("purge");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  std::vector<u8> data = MakePatternData(16, 2);
  MD5Hash hash = ComputeMD5(data);
  if (!WriteBytes(dir.Join("data.bin"), data))
  {
    std::cout << "  failed to write data.bin" << std::endl;
    return false;
  }

  std::string important_path = dir.Join("important.part1");
  std::vector<u8> keep = MakePatternData(32, 7);
  if (!WriteBytes(important_path, keep))
  {
    std::cout << "  failed to write important.part1" << std::endl;
    return false;
  }

  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, data.size(), hash, hash, AsciiToUtf16("data.bin"));

  std::vector<u8> par = BuildPar1Buffer(kProgramVersionOther, 0, 1, filelist, 0, 0, {});
  std::string par_path = dir.Join("set.par");
  if (!WriteBytes(par_path, par))
  {
    std::cout << "  failed to write set.par" << std::endl;
    return false;
  }

  Result r = RunPar1Repair(par_path, {important_path}, true, true);
  if (r != eSuccess)
  {
    std::cout << "  repair returned " << r << " (expected " << eSuccess << ")" << std::endl;
    ok = false;
  }

  if (!DiskFile::FileExists(important_path))
  {
    std::cout << "  important.part1 was deleted by purgefiles=true" << std::endl;
    ok = false;
  }

  return ok;
}

// Test 3: Zero-byte source files fail verification and repair.
static bool test_zero_byte_source_file(void)
{
  TempDir dir("empty");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  std::vector<u8> empty;
  if (!WriteBytes(dir.Join("empty.bin"), empty))
  {
    std::cout << "  failed to create empty.bin" << std::endl;
    return false;
  }

  MD5Hash empty_md5 = ComputeMD5(empty);
  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, 0, empty_md5, empty_md5, AsciiToUtf16("empty.bin"));

  std::vector<u8> par = BuildPar1Buffer(kProgramVersionOther, 0, 1, filelist, 0, 0, {});
  std::vector<u8> p01 = BuildPar1Buffer(kProgramVersionOther, 1, 1, filelist, sizeof(PAR1FILEHEADER) + filelist.size(), 0, {});

  std::string par_path = dir.Join("set.par");
  std::string p01_path = dir.Join("set.p01");
  if (!WriteBytes(par_path, par) || !WriteBytes(p01_path, p01))
  {
    std::cout << "  failed to write PAR1 fixtures" << std::endl;
    return false;
  }

  bool ok = true;
  Result verify_result = RunPar1Repair(par_path, {}, false, false);
  if (verify_result != eSuccess)
  {
    std::cout << "  verify returned " << verify_result
              << " (expected " << eSuccess << ")" << std::endl;
    ok = false;
  }

  Result repair_result = RunPar1Repair(par_path, {}, true, false);
  if (repair_result != eSuccess)
  {
    std::cout << "  repair returned " << repair_result
              << " (expected " << eSuccess << ")" << std::endl;
    ok = false;
  }

  return ok;
}

// Test 4: LoadRecoveryFile mutates ignore16kfilehash and blocksize before validating.
static bool test_load_recovery_file_state_mutation(void)
{
  bool ok = true;

  // Case A: corrupt set.p01 clears ignore16kfilehash set by valid SmartPAR 1.1 set.par.
  {
    TempDir dir("mutA");
    if (!dir.Valid())
    {
      std::cout << "  Case A: could not create temp dir" << std::endl;
      return false;
    }

    std::vector<u8> data = MakePatternData(20000, 4);
    if (!WriteBytes(dir.Join("data.bin"), data))
    {
      std::cout << "  Case A: failed to write data.bin" << std::endl;
      return false;
    }

    MD5Hash hashfull = ComputeMD5(data);
    MD5Hash bogus16k = FillHash(0xaa);

    std::vector<u8> filelist;
    AppendFileEntry(filelist, INPARITYVOLUME, data.size(), hashfull, bogus16k, AsciiToUtf16("data.bin"));

    std::vector<u8> par = BuildPar1Buffer(kProgramVersionSmartPar11, 0, 1, filelist, 0, 0, {});
    std::vector<u8> corrupt_p01(sizeof(PAR1FILEHEADER), 0);
    PAR1FILEHEADER badhdr;
    memset(&badhdr, 0, sizeof(badhdr));
    badhdr.magic = par1_magic;
    badhdr.fileversion = kFileVersion10;
    badhdr.programversion = kProgramVersionOther;
    badhdr.controlhash = FillHash(0xff);
    memcpy(corrupt_p01.data(), &badhdr, sizeof(badhdr));

    std::string par_path = dir.Join("set.par");
    std::string p01_path = dir.Join("set.p01");
    if (!WriteBytes(par_path, par) || !WriteBytes(p01_path, corrupt_p01))
    {
      std::cout << "  Case A: failed to write PAR1 fixtures" << std::endl;
      return false;
    }

    Result r = RunPar1Repair(par_path, {}, false, false);
    if (r != eSuccess)
    {
      std::cout << "  Case A: verify returned " << r
                << " (expected " << eSuccess << ")" << std::endl;
      ok = false;
    }
  }

  // Case B: truncated set.par leaves blocksize=999999, rejecting valid set.p01.
  {
    TempDir dir("mutB");
    if (!dir.Valid())
    {
      std::cout << "  Case B: could not create temp dir" << std::endl;
      return false;
    }

    std::vector<u8> trunc_filelist;
    AppendFileEntry(trunc_filelist, INPARITYVOLUME, 999999, FillHash(0x01), FillHash(0x01), AsciiToUtf16("big.bin"));
    // Append a truncated second entry smaller than sizeof(PAR1FILEENTRY).
    trunc_filelist.resize(trunc_filelist.size() + 16, 0x42);

    std::vector<u8> trunc_par = BuildPar1Buffer(kProgramVersionOther, 0, 2, trunc_filelist, 0, 0, {});

    std::vector<u8> data = MakePatternData(16, 9);
    MD5Hash hash = ComputeMD5(data);
    std::vector<u8> valid_filelist;
    AppendFileEntry(valid_filelist, INPARITYVOLUME, data.size(), hash, hash, AsciiToUtf16("data.bin"));

    u64 dataoffset = sizeof(PAR1FILEHEADER) + valid_filelist.size();
    std::vector<u8> p01 = BuildPar1Buffer(kProgramVersionOther, 1, 1, valid_filelist, dataoffset, data.size(), data);

    std::string par_path = dir.Join("set.par");
    std::string p01_path = dir.Join("set.p01");
    if (!WriteBytes(par_path, trunc_par) || !WriteBytes(p01_path, p01))
    {
      std::cout << "  Case B: failed to write PAR1 fixtures" << std::endl;
      return false;
    }

    Result r = RunPar1Repair(par_path, {}, false, false);
    if (r != eRepairPossible)
    {
      std::cout << "  Case B: verify returned " << r
                << " (expected " << eRepairPossible << ")" << std::endl;
      ok = false;
    }
  }

  return ok;
}

// Test 5: sourcefiles.size() > 255 causes verify/repair contradiction in GF(2^8).
static bool test_more_than_255_source_files(void)
{
  TempDir dir("gt255");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  const size_t kFileCount = 256;
  const size_t kFileSize = 16;

  std::vector<u8> filelist;
  std::vector<u8> parity(kFileSize, 0);

  for (size_t i = 0; i < kFileCount; ++i)
  {
    char namebuf[32];
    std::snprintf(namebuf, sizeof(namebuf), "f%03u.bin", static_cast<unsigned>(i));
    std::string name(namebuf);

    std::vector<u8> data = MakePatternData(kFileSize, static_cast<u8>(i + 1));
    MD5Hash hash = ComputeMD5(data);
    AppendFileEntry(filelist, INPARITYVOLUME, kFileSize, hash, hash, AsciiToUtf16(name));

    // Leave f255.bin missing on disk.
    if (i < kFileCount - 1)
    {
      if (!WriteBytes(dir.Join(name), data))
      {
        std::cout << "  failed to write " << name << std::endl;
        return false;
      }
    }

    // Volume 2 uses exponent 1: parity = sum(base^1 * data), with base = (u8)(i + 1).
    Galois8 coeff(static_cast<u8>(i + 1));
    for (size_t b = 0; b < kFileSize; ++b)
    {
      Galois8 term = coeff * Galois8(data[b]);
      parity[b] ^= term.Value();
    }
  }

  std::vector<u8> par = BuildPar1Buffer(kProgramVersionOther, 0, kFileCount, filelist, 0, 0, {});
  u64 dataoffset = sizeof(PAR1FILEHEADER) + filelist.size();
  std::vector<u8> p02 = BuildPar1Buffer(kProgramVersionOther, 2, kFileCount, filelist, dataoffset, kFileSize, parity);

  std::string par_path = dir.Join("set.par");
  std::string p02_path = dir.Join("set.p02");
  if (!WriteBytes(par_path, par) || !WriteBytes(p02_path, p02))
  {
    std::cout << "  failed to write PAR1 fixtures" << std::endl;
    return false;
  }

  Result verify_result = RunPar1Repair(par_path, {}, false, false);
  Result repair_result = RunPar1Repair(par_path, {}, true, false);
  if (verify_result == eRepairPossible && repair_result == eRepairNotPossible)
  {
    std::cout << "  verify/repair contradiction: verify=" << verify_result
              << " repair=" << repair_result << std::endl;
    return false;
  }

  return true;
}

// Test 6: Par1RepairerSourceFile UTF-16LE decoding and odd/directory entry rejection.
static u64 GetPathStatSize(const std::string &path)
{
#ifdef _WIN32
  return DiskFile::GetFileSize(path);
#else
  struct stat st;
  if (stat(path.c_str(), &st) == 0)
    return static_cast<u64>(st.st_size);
  return 0;
#endif
}

static bool test_utf16_and_invalid_names(void)
{
  bool ok = true;

  struct Utf16Case
  {
    const char *label;
    std::vector<u16> utf16;
    const char *expected_utf8;
  };

  const Utf16Case cases[] = {
    {
      "cafe",
      {'c', 'a', 'f', 0x00E9, '.', 'b', 'i', 'n'},
      "caf\xc3\xa9.bin"
    },
    {
      "cjk",
      {0x65E5, '.', 'b', 'i', 'n'},
      "\xe6\x97\xa5.bin"
    },
    {
      "low_byte_slash",
      {'x', 0x612F, 'y'},
      "x\xe6\x84\xafy"
    }
  };

  ErrorLog errorlog;
  for (const Utf16Case &tc : cases)
  {
    std::vector<u8> raw = BuildFileEntryBytes(
      sizeof(PAR1FILEENTRY) + tc.utf16.size() * sizeof(u16),
      INPARITYVOLUME,
      16,
      FillHash(0x01),
      FillHash(0x01),
      tc.utf16);
    Par1RepairerSourceFile sf(&errorlog, reinterpret_cast<PAR1FILEENTRY *>(raw.data()), "");
    if (sf.FileName() != tc.expected_utf8)
    {
      std::cout << "  UTF-16LE case '" << tc.label << "' decoded to \""
                << sf.FileName() << "\" (expected \"" << tc.expected_utf8 << "\")"
                << std::endl;
      ok = false;
    }
  }

  // Invalid entry: odd entrysize = 57 (0 UTF-16 code units).
  {
    TempDir dir("odd");
    if (!dir.Valid())
    {
      std::cout << "  odd entrysize: could not create temp dir" << std::endl;
      return false;
    }

    u64 dirsize = GetPathStatSize(dir.Path());
    std::vector<u8> filelist = BuildFileEntryBytes(57, INPARITYVOLUME, dirsize, FillHash(0x01), FillHash(0x01), {});
    std::vector<u8> par = BuildPar1Buffer(kProgramVersionOther, 0, 1, filelist, 0, 0, {});
    std::string par_path = dir.Join("set.par");
    if (!WriteBytes(par_path, par))
    {
      std::cout << "  odd entrysize: failed to write set.par" << std::endl;
      return false;
    }

    std::ostringstream sout;
    std::ostringstream serr;
    Backends backends;
    Par1RepairerAccessor loader(sout, serr, backends);
    size_t src_count = 0;
    size_t extra_count = 0;
    bool loaded = loader.LoadOne(par_path, src_count, extra_count);
    Result r = RunPar1Repair(par_path, {}, false, false);
    if ((loaded && (src_count > 0 || extra_count > 0)) || r == eFileIOError)
    {
      std::cout << "  odd entrysize=57 was not rejected: loaded=" << loaded
                << " sourcefiles=" << src_count
                << " extrafiles=" << extra_count
                << " result=" << r << std::endl;
      ok = false;
    }
  }

  // Invalid entry: trailing-slash directory name "foo/".
  {
    TempDir dir("slash");
    if (!dir.Valid())
    {
      std::cout << "  trailing slash: could not create temp dir" << std::endl;
      return false;
    }

    u64 dirsize = GetPathStatSize(dir.Path());
    std::vector<u8> filelist;
    AppendFileEntry(filelist, INPARITYVOLUME, dirsize, FillHash(0x01), FillHash(0x01), AsciiToUtf16("foo/"));
    std::vector<u8> par = BuildPar1Buffer(kProgramVersionOther, 0, 1, filelist, 0, 0, {});
    std::string par_path = dir.Join("set.par");
    if (!WriteBytes(par_path, par))
    {
      std::cout << "  trailing slash: failed to write set.par" << std::endl;
      return false;
    }

    std::ostringstream sout;
    std::ostringstream serr;
    Backends backends;
    Par1RepairerAccessor loader(sout, serr, backends);
    size_t src_count = 0;
    size_t extra_count = 0;
    bool loaded = loader.LoadOne(par_path, src_count, extra_count);
    Result r = RunPar1Repair(par_path, {}, false, false);
    if ((loaded && (src_count > 0 || extra_count > 0)) || r == eFileIOError)
    {
      std::cout << "  trailing-slash \"foo/\" was not rejected: loaded=" << loaded
                << " sourcefiles=" << src_count
                << " extrafiles=" << extra_count
                << " result=" << r << std::endl;
      ok = false;
    }
  }

  return ok;
}

int main(void)
{
  struct TestCase
  {
    const char *name;
    bool (*fn)(void);
  };

  const TestCase tests[] = {
    {"test_offset_and_alloc_wrap", test_offset_and_alloc_wrap},
    {"test_is_par_filename_purge", test_is_par_filename_purge},
    {"test_zero_byte_source_file", test_zero_byte_source_file},
    {"test_load_recovery_file_state_mutation", test_load_recovery_file_state_mutation},
    {"test_more_than_255_source_files", test_more_than_255_source_files},
    {"test_utf16_and_invalid_names", test_utf16_and_invalid_names},
  };

  int failed = 0;
  int total = static_cast<int>(sizeof(tests) / sizeof(tests[0]));

  for (int i = 0; i < total; ++i)
  {
    bool passed = false;
    try
    {
      passed = tests[i].fn();
    }
    catch (const std::exception &ex)
    {
      std::cout << "  unhandled exception: " << ex.what() << std::endl;
      passed = false;
    }
    catch (...)
    {
      std::cout << "  unhandled non-std exception" << std::endl;
      passed = false;
    }

    if (passed)
    {
      std::cout << "PASS: " << tests[i].name << std::endl;
    }
    else
    {
      std::cout << "FAIL: " << tests[i].name << std::endl;
      ++failed;
    }
  }

  std::cout << "Summary: " << (total - failed) << "/" << total << " passed, "
            << failed << " failed." << std::endl;
  return failed == 0 ? 0 : 1;
}
