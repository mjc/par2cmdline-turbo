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

#include "libpar2internal.h"

#include <par2/cli.h>
#include <par2/libpar2.h>

#include <cerrno>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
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
#include "utf8.h"
#else
#include <dirent.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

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
  std::wstring wpath;
  if (utf8::Utf8ToWide(path, wpath))
    _wrmdir(wpath.c_str());
#else
  DIR *dir = opendir(path.c_str());
  if (!dir)
    return;
  while (struct dirent *entry = readdir(dir))
  {
    if (std::strcmp(entry->d_name, ".") == 0 || std::strcmp(entry->d_name, "..") == 0)
      continue;
    std::string child = path + PATHSEP + entry->d_name;
    struct stat st;
    if (lstat(child.c_str(), &st) == 0 && S_ISDIR(st.st_mode))
      RemoveTree(child);
    else
      unlink(child.c_str());
  }
  closedir(dir);
  rmdir(path.c_str());
#endif
}

class TempDir
{
public:
  explicit TempDir(const char *tag)
  {
#ifdef _WIN32
    char buf[256];
    std::snprintf(buf, sizeof(buf), "par1_test_%s_%d", tag, _getpid());
    std::wstring wbuf;
    if (utf8::Utf8ToWide(buf, wbuf) && _wmkdir(wbuf.c_str()) == 0)
      path = buf;
#else
    std::string tmpl = std::string("/tmp/par1_test_") + tag + "_XXXXXX";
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

static MD5Hash Md5(const void *data, size_t size)
{
  MD5Context ctx;
  if (size > 0)
    ctx.Update(data, size);
  MD5Hash hash;
  ctx.Final(hash);
  return hash;
}

static MD5Hash Md5(const std::vector<u8> &data)
{
  return Md5(data.empty() ? 0 : data.data(), data.size());
}

static MD5Hash Md5_16k(const std::vector<u8> &data)
{
  size_t len = data.size() < 16384 ? data.size() : 16384;
  return Md5(data.empty() ? 0 : data.data(), len);
}

static std::vector<u8> MakePattern(size_t size, u8 seed)
{
  std::vector<u8> data(size);
  u32 state = 0x2468ace1u ^ (static_cast<u32>(seed) * 2654435761u);
  for (size_t i = 0; i < size; ++i)
  {
    state = state * 1664525u + 1013904223u;
    data[i] = static_cast<u8>((state >> 24) ^ (i & 0xff));
  }
  return data;
}

static std::string GetCurrentDir(void)
{
#ifdef _WIN32
  wchar_t *wbuf = _wgetcwd(0, 0);
  if (!wbuf)
    return std::string();
  std::string out;
  const bool ok = utf8::WideToUtf8(wbuf, out);
  std::free(wbuf);
  return ok ? out : std::string();
#else
  std::vector<char> buf(1024);
  for (;;)
  {
    if (getcwd(buf.data(), buf.size()) != 0)
      return std::string(buf.data());
    if (errno != ERANGE || buf.size() >= (1u << 20))
      return std::string();
    buf.resize(buf.size() * 2);
  }
#endif
}

static bool SetCurrentDir(const std::string &dir)
{
#ifdef _WIN32
  std::wstring wdir;
  return utf8::Utf8ToWide(dir, wdir) && _wchdir(wdir.c_str()) == 0;
#else
  return chdir(dir.c_str()) == 0;
#endif
}

class CwdGuard
{
public:
  explicit CwdGuard(const std::string &target) : saved(GetCurrentDir()), active(false)
  {
    if (!saved.empty())
      active = SetCurrentDir(target);
  }

  ~CwdGuard(void)
  {
    if (active && !saved.empty())
      (void)SetCurrentDir(saved);
  }

  CwdGuard(const CwdGuard &) = delete;
  CwdGuard &operator=(const CwdGuard &) = delete;

  bool Active(void) const { return active; }

private:
  std::string saved;
  bool active;
};

static MD5Hash FillHash(u8 value)
{
  MD5Hash h;
  std::memset(h.hash, value, sizeof(h.hash));
  return h;
}

static bool Write(const std::string &filename, const void *data, size_t size)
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

static bool Write(const std::string &filename, const std::vector<u8> &data)
{
  return Write(filename, data.empty() ? 0 : data.data(), data.size());
}

static bool Read(const std::string &filename, std::vector<u8> &out)
{
  out.clear();
  DiskFile df;
  if (!df.Open(filename))
    return false;
  u64 size = df.FileSize();
  out.resize(static_cast<size_t>(size));
  if (size > 0 && !df.Read(0, out.data(), static_cast<size_t>(size)))
  {
    df.Close();
    out.clear();
    return false;
  }
  return df.Close();
}

static std::vector<u16> Utf16(const std::string &s)
{
  std::vector<u16> out;
  out.reserve(s.size());
  for (char c : s)
    out.push_back(static_cast<u16>(static_cast<unsigned char>(c)));
  return out;
}

static void AppendEntry(std::vector<u8> &filelist,
                        u64 status,
                        u64 filesize,
                        const MD5Hash &hashfull,
                        const MD5Hash &hash16k,
                        const std::vector<u16> &name,
                        u64 entrysize_override = 0)
{
  size_t minsize = sizeof(PAR1FILEENTRY) + name.size() * sizeof(u16);
  u64 entrysize = entrysize_override ? entrysize_override : minsize;
  size_t allocsize = static_cast<size_t>(entrysize);
  if (allocsize < minsize)
    allocsize = minsize;

  size_t offset = filelist.size();
  filelist.resize(offset + allocsize, 0);

  PAR1FILEENTRY entry;
  entry.entrysize = entrysize;
  entry.status = status;
  entry.filesize = filesize;
  entry.hashfull = hashfull;
  entry.hash16k = hash16k;
  std::memcpy(filelist.data() + offset, &entry, sizeof(entry));

  for (size_t i = 0; i < name.size(); ++i)
  {
    leu16 codeunit;
    codeunit = name[i];
    std::memcpy(filelist.data() + offset + sizeof(PAR1FILEENTRY) + i * sizeof(u16),
                &codeunit,
                sizeof(codeunit));
  }
}

static std::vector<u8> BuildPar1(u32 programversion,
                                 u64 volumenumber,
                                 u64 numberoffiles,
                                 const std::vector<u8> &filelist,
                                 u64 dataoffset,
                                 u64 datasize,
                                 const std::vector<u8> &data)
{
  std::vector<u8> buf(sizeof(PAR1FILEHEADER) + filelist.size() + data.size(), 0);

  PAR1FILEHEADER header;
  std::memset(&header, 0, sizeof(header));
  header.magic = par1_magic;
  header.fileversion = kFileVersion10;
  header.programversion = programversion;
  header.sethash = Md5(filelist);
  header.volumenumber = volumenumber;
  header.numberoffiles = numberoffiles;
  header.filelistoffset = sizeof(PAR1FILEHEADER);
  header.filelistsize = filelist.size();
  header.dataoffset = dataoffset;
  header.datasize = datasize;

  std::memcpy(buf.data(), &header, sizeof(header));
  if (!filelist.empty())
    std::memcpy(buf.data() + sizeof(PAR1FILEHEADER), filelist.data(), filelist.size());
  if (!data.empty())
    std::memcpy(buf.data() + sizeof(PAR1FILEHEADER) + filelist.size(), data.data(), data.size());

  MD5Hash control = Md5(buf.data() + offsetof(PAR1FILEHEADER, sethash),
                        buf.size() - offsetof(PAR1FILEHEADER, sethash));
  std::memcpy(buf.data() + offsetof(PAR1FILEHEADER, controlhash), &control, sizeof(control));
  return buf;
}

static Result RunPar1(const std::string &parpath,
                      const std::vector<std::string> &extrafiles,
                      bool dorepair)
{
  std::ostringstream sout;
  std::ostringstream serr;
  Backends backends;
  return par1repair(sout, serr, nlSilent, kMemoryLimit, 1, parpath, extrafiles, dorepair, false, 0, backends);
}

static Result RunCli(const std::vector<std::string> &args,
                     std::ostringstream &sout,
                     std::ostringstream &serr)
{
  std::vector<const char *> argv;
  argv.reserve(args.size());
  for (const std::string &a : args)
    argv.push_back(a.c_str());
  return par2::run(static_cast<int>(argv.size()), argv.data(), sout, serr);
}

class Par1Accessor : public Par1Repairer
{
public:
  Par1Accessor(std::ostream &sout, std::ostream &serr, const Backends &backends)
    : Par1Repairer(sout, serr, nlSilent, 0, backends)
  {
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

  bool TestAllocateBuffersWrap(void)
  {
    ErrorLog log;
    u8 raw[sizeof(PAR1FILEENTRY) + 2];
    std::vector<u8> entry;
    AppendEntry(entry, INPARITYVOLUME, 16, FillHash(1), FillHash(1), Utf16("a"));
    std::memcpy(raw, entry.data(), sizeof(raw));
    Par1RepairerSourceFile sf1(&log, reinterpret_cast<PAR1FILEENTRY *>(raw), "");
    Par1RepairerSourceFile sf2(&log, reinterpret_cast<PAR1FILEENTRY *>(raw), "");
    blocksize = (1ULL << 63) + 16;
    verifylist.push_back(&sf1);
    verifylist.push_back(&sf2);
    try
    {
      bool ok = AllocateBuffers(4096);
      return ok && chunksize == 2048;
    }
    catch (const std::bad_alloc &)
    {
      return false;
    }
  }
};

// Pair 1: 64-bit wrap in dataoffset + datasize and blocksize * verifylist.size().
static bool test_offset_and_alloc_wrap(void)
{
  TempDir dir("wrap");
  if (!dir.Valid())
    return false;

  const u64 kHuge = 0x8000000000000000ULL;
  std::vector<u8> filelist;
  AppendEntry(filelist, INPARITYVOLUME, 16, FillHash(0x11), FillHash(0x11), Utf16("a"));
  AppendEntry(filelist, INPARITYVOLUME, 16, FillHash(0x22), FillHash(0x22), Utf16("b"));
  AppendEntry(filelist, 0, kHuge, FillHash(0x33), FillHash(0x33), Utf16("c"));

  const u64 expected_size = sizeof(PAR1FILEHEADER) + filelist.size();
  const u64 wrapped_offset = kHuge + expected_size;
  std::string par_path = dir.Join("set.par");
  std::string p01_path = dir.Join("set.p01");
  std::string p02_path = dir.Join("set.p02");
  if (!Write(par_path, BuildPar1(kProgramVersionOther, 0, 3, filelist, 0, 0, {})) ||
      !Write(p01_path, BuildPar1(kProgramVersionOther, 1, 3, filelist, wrapped_offset, kHuge, {})) ||
      !Write(p02_path, BuildPar1(kProgramVersionOther, 2, 3, filelist, wrapped_offset, kHuge, {})))
    return false;

  bool ok = true;
  Result verify_result = RunPar1(par_path, {}, false);
  if (verify_result != eRepairNotPossible)
  {
    std::cout << "  verify returned " << verify_result
              << " (expected " << eRepairNotPossible << ")" << std::endl;
    ok = false;
  }

  try
  {
    Result repair_result = RunPar1(par_path, {}, true);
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

  std::ostringstream sout;
  std::ostringstream serr;
  Backends backends;
  Par1Accessor accessor(sout, serr, backends);
  if (!accessor.TestAllocateBuffersWrap())
  {
    std::cout << "  AllocateBuffers wrapped blocksize * verifylist.size()" << std::endl;
    ok = false;
  }

  return ok;
}

// Pair 2: Relative searchpath bypasses diskfilemap dedup for extra files.
static bool test_relative_searchpath_extra_dedup(void)
{
  TempDir dir("reldedup");
  if (!dir.Valid())
    return false;

  std::vector<u8> content = MakePattern(128, 1);
  MD5Hash hashfull = Md5(content);
  MD5Hash hash16k = Md5_16k(content);

  std::vector<u8> filelist;
  AppendEntry(filelist, INPARITYVOLUME, content.size(), hashfull, hash16k, Utf16("a.bin"));
  AppendEntry(filelist, INPARITYVOLUME, content.size(), hashfull, hash16k, Utf16("b.bin"));

  if (!Write(dir.Join("set.par"), BuildPar1(kProgramVersionOther, 0, 2, filelist, 0, 0, {})) ||
      !Write(dir.Join("a.bin"), content))
    return false;

  Result r = eLogicError;
  bool a_exists = false;
  bool b_exists = false;
  {
    CwdGuard cwd(dir.Path());
    if (!cwd.Active())
      return false;

    std::ostringstream sout;
    std::ostringstream serr;
    r = RunCli({"par2", "repair", "set.par", "a.bin"}, sout, serr);
    a_exists = DiskFile::FileExists("a.bin");
    b_exists = DiskFile::FileExists("b.bin");
  }

  bool ok = true;
  if (r != eRepairNotPossible)
  {
    std::cout << "  repair returned " << r << " (expected " << eRepairNotPossible << ")" << std::endl;
    ok = false;
  }
  if (!a_exists)
  {
    std::cout << "  a.bin was renamed away (b.bin exists=" << (b_exists ? "true" : "false") << ")" << std::endl;
    ok = false;
  }
  return ok;
}

// Pair 3: Colliding stripped basenames overwrite a.bin and trip assert(success).
static bool test_colliding_stripped_basename(void)
{
  TempDir dir("collide");
  if (!dir.Valid())
    return false;

  std::vector<u8> d1 = MakePattern(64, 11);
  std::vector<u8> d2 = MakePattern(64, 22);
  std::vector<u8> filelist;
  AppendEntry(filelist, INPARITYVOLUME, d1.size(), Md5(d1), Md5_16k(d1), Utf16("dir1/a.bin"));
  AppendEntry(filelist, INPARITYVOLUME, d2.size(), Md5(d2), Md5_16k(d2), Utf16("dir2/a.bin"));

  std::string set_par = dir.Join("set.par");
  std::string e1_path = dir.Join("e1.bin");
  std::string e2_path = dir.Join("e2.bin");
  if (!Write(set_par, BuildPar1(kProgramVersionOther, 0, 2, filelist, 0, 0, {})) ||
      !Write(e1_path, d1) ||
      !Write(e2_path, d2))
    return false;

  bool ok = true;
#ifndef _WIN32
  std::cout.flush();
  std::fflush(stdout);
  std::fflush(stderr);
  pid_t pid = fork();
  if (pid < 0)
    return false;
  if (pid == 0)
  {
    alarm(10);
    std::ostringstream sout;
    std::ostringstream serr;
    Result r = RunCli({"par2", "repair", set_par, e1_path, e2_path}, sout, serr);
    _exit(r == eFileIOError ? 0 : 2);
  }
  int status = 0;
  if (waitpid(pid, &status, 0) != pid)
    return false;
  if (WIFSIGNALED(status))
  {
    std::cout << "  child crashed with signal " << WTERMSIG(status) << std::endl;
    ok = false;
  }
  else if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
  {
    std::cout << "  child exited abnormally (status=" << status << ")" << std::endl;
    ok = false;
  }
#else
  std::ostringstream sout;
  std::ostringstream serr;
  if (RunCli({"par2", "repair", set_par, e1_path, e2_path}, sout, serr) != eFileIOError)
    ok = false;
#endif

  std::vector<u8> e1_after;
  std::vector<u8> e2_after;
  if (!Read(e1_path, e1_after) || e1_after != d1 ||
      !Read(e2_path, e2_after) || e2_after != d2)
  {
    std::cout << "  input file data was destroyed or moved" << std::endl;
    ok = false;
  }
  return ok;
}

// Pair 4: Zero-byte source files never verify or repair to eSuccess.
static bool test_zero_byte_source_file(void)
{
  TempDir dir("empty");
  if (!dir.Valid())
    return false;

  std::vector<u8> empty;
  if (!Write(dir.Join("empty.bin"), empty))
    return false;

  MD5Hash empty_md5 = Md5(empty);
  std::vector<u8> filelist;
  AppendEntry(filelist, INPARITYVOLUME, 0, empty_md5, empty_md5, Utf16("empty.bin"));

  std::string par_path = dir.Join("set.par");
  std::string p01_path = dir.Join("set.p01");
  if (!Write(par_path, BuildPar1(kProgramVersionOther, 0, 1, filelist, 0, 0, {})) ||
      !Write(p01_path, BuildPar1(kProgramVersionOther, 1, 1, filelist, sizeof(PAR1FILEHEADER) + filelist.size(), 0, {})))
    return false;

  bool ok = true;
  Result verify_result = RunPar1(par_path, {}, false);
  if (verify_result != eSuccess)
  {
    std::cout << "  verify returned " << verify_result << " (expected " << eSuccess << ")" << std::endl;
    ok = false;
  }
  Result repair_result = RunPar1(par_path, {}, true);
  if (repair_result != eSuccess)
  {
    std::cout << "  repair returned " << repair_result << " (expected " << eSuccess << ")" << std::endl;
    ok = false;
  }
  return ok;
}

static u64 GetPathStatSize(const std::string &path)
{
#ifdef _WIN32
  return DiskFile::GetFileSize(path);
#else
  struct stat st;
  return stat(path.c_str(), &st) == 0 ? static_cast<u64>(st.st_size) : 0;
#endif
}

// Pair 5: UTF-16LE decoding, odd entrysize, and trailing-slash directory names.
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
    {"cafe", {'c', 'a', 'f', 0x00E9, '.', 'b', 'i', 'n'}, "caf\xc3\xa9.bin"},
    {"cjk", {0x65E5, '.', 'b', 'i', 'n'}, "\xe6\x97\xa5.bin"},
    {"low_byte_slash", {'x', 0x612F, 'y'}, "x\xe6\x84\xafy"},
  };

  ErrorLog errorlog;
  for (const Utf16Case &tc : cases)
  {
    std::vector<u8> raw;
    AppendEntry(raw, INPARITYVOLUME, 16, FillHash(0x01), FillHash(0x01), tc.utf16);
    Par1RepairerSourceFile sf(&errorlog, reinterpret_cast<PAR1FILEENTRY *>(raw.data()), "");
    if (sf.FileName() != tc.expected_utf8)
    {
      std::cout << "  UTF-16LE case '" << tc.label << "' decoded to \""
                << sf.FileName() << "\" (expected \"" << tc.expected_utf8 << "\")" << std::endl;
      ok = false;
    }
  }

  struct InvalidCase
  {
    const char *tag;
    std::vector<u16> name;
    u64 entrysize_override;
  };

  const InvalidCase invalid[] = {
    {"odd", {}, 57},
    {"slash", Utf16("foo/"), 0},
  };

  for (const InvalidCase &ic : invalid)
  {
    TempDir dir(ic.tag);
    if (!dir.Valid())
      return false;

    u64 dirsize = GetPathStatSize(dir.Path());
    std::vector<u8> filelist;
    AppendEntry(filelist, INPARITYVOLUME, dirsize, FillHash(0x01), FillHash(0x01), ic.name, ic.entrysize_override);
    std::string par_path = dir.Join("set.par");
    if (!Write(par_path, BuildPar1(kProgramVersionOther, 0, 1, filelist, 0, 0, {})))
      return false;

    std::ostringstream sout;
    std::ostringstream serr;
    Backends backends;
    Par1Accessor loader(sout, serr, backends);
    size_t src_count = 0;
    size_t extra_count = 0;
    bool loaded = loader.LoadOne(par_path, src_count, extra_count);
    Result r = RunPar1(par_path, {}, false);
    if ((loaded && (src_count > 0 || extra_count > 0)) || r == eFileIOError)
    {
      std::cout << "  invalid case '" << ic.tag << "' not rejected: loaded=" << loaded
                << " sourcefiles=" << src_count << " extrafiles=" << extra_count
                << " result=" << r << std::endl;
      ok = false;
    }
  }

  return ok;
}

// Pair 6: LoadRecoveryFile mutates ignore16kfilehash and blocksize before validating.
static bool test_load_recovery_file_state_mutation(void)
{
  bool ok = true;

  // Case A: corrupt set.p01 clears ignore16kfilehash set by valid SmartPAR 1.1 set.par.
  {
    TempDir dir("mutA");
    if (!dir.Valid())
      return false;

    std::vector<u8> data = MakePattern(20000, 4);
    std::vector<u8> filelist;
    AppendEntry(filelist, INPARITYVOLUME, data.size(), Md5(data), FillHash(0xaa), Utf16("data.bin"));

    std::vector<u8> corrupt_p01(sizeof(PAR1FILEHEADER), 0);
    PAR1FILEHEADER badhdr;
    std::memset(&badhdr, 0, sizeof(badhdr));
    badhdr.magic = par1_magic;
    badhdr.fileversion = kFileVersion10;
    badhdr.programversion = kProgramVersionOther;
    badhdr.controlhash = FillHash(0xff);
    std::memcpy(corrupt_p01.data(), &badhdr, sizeof(badhdr));

    std::string par_path = dir.Join("set.par");
    if (!Write(dir.Join("data.bin"), data) ||
        !Write(par_path, BuildPar1(kProgramVersionSmartPar11, 0, 1, filelist, 0, 0, {})) ||
        !Write(dir.Join("set.p01"), corrupt_p01))
      return false;

    Result r = RunPar1(par_path, {}, false);
    if (r != eSuccess)
    {
      std::cout << "  Case A: verify returned " << r << " (expected " << eSuccess << ")" << std::endl;
      ok = false;
    }
  }

  // Case B: truncated set.par leaves blocksize=999999, rejecting valid set.p01.
  {
    TempDir dir("mutB");
    if (!dir.Valid())
      return false;

    std::vector<u8> trunc_filelist;
    AppendEntry(trunc_filelist, INPARITYVOLUME, 999999, FillHash(0x01), FillHash(0x01), Utf16("big.bin"));
    trunc_filelist.resize(trunc_filelist.size() + 16, 0x42);

    std::vector<u8> data = MakePattern(16, 9);
    MD5Hash hash = Md5(data);
    std::vector<u8> valid_filelist;
    AppendEntry(valid_filelist, INPARITYVOLUME, data.size(), hash, hash, Utf16("data.bin"));

    std::string par_path = dir.Join("set.par");
    u64 dataoffset = sizeof(PAR1FILEHEADER) + valid_filelist.size();
    if (!Write(par_path, BuildPar1(kProgramVersionOther, 0, 2, trunc_filelist, 0, 0, {})) ||
        !Write(dir.Join("set.p01"), BuildPar1(kProgramVersionOther, 1, 1, valid_filelist, dataoffset, data.size(), data)))
      return false;

    Result r = RunPar1(par_path, {}, false);
    if (r != eRepairPossible)
    {
      std::cout << "  Case B: verify returned " << r << " (expected " << eRepairPossible << ")" << std::endl;
      ok = false;
    }
  }

  return ok;
}

// Pair 7: Non-parity entry (status=0) inflates blocksize, rejecting valid .p01.
static bool test_nonparity_inflates_blocksize(void)
{
  TempDir dir("nonparity");
  if (!dir.Valid())
    return false;

  std::vector<u8> a_data = MakePattern(100, 2);
  std::vector<u8> big_data = MakePattern(500, 3);
  std::vector<u8> filelist;
  AppendEntry(filelist, INPARITYVOLUME, a_data.size(), Md5(a_data), Md5_16k(a_data), Utf16("a.bin"));
  AppendEntry(filelist, 0, big_data.size(), Md5(big_data), Md5_16k(big_data), Utf16("big_nonparity.bin"));

  std::string set_par = dir.Join("set.par");
  std::string a_path = dir.Join("a.bin");
  u64 dataoffset = sizeof(PAR1FILEHEADER) + filelist.size();
  if (!Write(set_par, BuildPar1(kProgramVersionOther, 0, 2, filelist, 0, 0, {})) ||
      !Write(dir.Join("set.p01"), BuildPar1(kProgramVersionOther, 1, 2, filelist, dataoffset, a_data.size(), a_data)) ||
      !Write(dir.Join("big_nonparity.bin"), big_data))
    return false;

  std::ostringstream sout;
  std::ostringstream serr;
  Result r = RunCli({"par2", "repair", set_par}, sout, serr);

  bool ok = true;
  if (r != eSuccess)
  {
    std::cout << "  repair returned " << r << " (expected " << eSuccess << ")" << std::endl;
    ok = false;
  }
  std::vector<u8> restored;
  if (!Read(a_path, restored) || restored != a_data)
  {
    std::cout << "  a.bin was not restored with expected contents" << std::endl;
    ok = false;
  }
  return ok;
}

// Pair 8: sourcefiles.size() > 255 wraps u8 RS base and contradicts verify/repair.
static bool test_more_than_255_source_files(void)
{
  TempDir dir("gt255");
  if (!dir.Valid())
    return false;

  const size_t kFileCount = 256;
  const size_t kFileSize = 16;
  std::vector<u8> filelist;
  std::vector<u8> parity(kFileSize, 0);

  for (size_t i = 0; i < kFileCount; ++i)
  {
    char namebuf[32];
    std::snprintf(namebuf, sizeof(namebuf), "f%03u.bin", static_cast<unsigned>(i));
    std::vector<u8> data = MakePattern(kFileSize, static_cast<u8>(i + 1));
    MD5Hash hash = Md5(data);
    AppendEntry(filelist, INPARITYVOLUME, kFileSize, hash, hash, Utf16(namebuf));

    if (i < kFileCount - 1 && !Write(dir.Join(namebuf), data))
      return false;

    Galois8 coeff(static_cast<u8>(i + 1));
    for (size_t b = 0; b < kFileSize; ++b)
      parity[b] ^= (coeff * Galois8(data[b])).Value();
  }

  std::string par_path = dir.Join("set.par");
  u64 dataoffset = sizeof(PAR1FILEHEADER) + filelist.size();
  if (!Write(par_path, BuildPar1(kProgramVersionOther, 0, kFileCount, filelist, 0, 0, {})) ||
      !Write(dir.Join("set.p02"), BuildPar1(kProgramVersionOther, 2, kFileCount, filelist, dataoffset, kFileSize, parity)))
    return false;

  Result verify_result = RunPar1(par_path, {}, false);
  Result repair_result = RunPar1(par_path, {}, true);
  if (verify_result == eRepairPossible && repair_result == eRepairNotPossible)
  {
    std::cout << "  verify/repair contradiction: verify=" << verify_result
              << " repair=" << repair_result << std::endl;
    return false;
  }
  return true;
}

// Pair 9: VerifyDataFile prints sourcefile->FileName() instead of match->FileName().
static bool test_verify_wrong_match_name(void)
{
  TempDir dir("matchname");
  if (!dir.Valid())
    return false;

  std::vector<u8> data_a = MakePattern(80, 31);
  std::vector<u8> data_b = MakePattern(80, 42);
  std::vector<u8> filelist;
  AppendEntry(filelist, INPARITYVOLUME, data_a.size(), Md5(data_a), Md5_16k(data_a), Utf16("a.bin"));
  AppendEntry(filelist, INPARITYVOLUME, data_b.size(), Md5(data_b), Md5_16k(data_b), Utf16("b.bin"));

  std::string set_par = dir.Join("set.par");
  if (!Write(set_par, BuildPar1(kProgramVersionOther, 0, 2, filelist, 0, 0, {})) ||
      !Write(dir.Join("a.bin"), data_b) ||
      !Write(dir.Join("b.bin"), data_a))
    return false;

  std::ostringstream sout;
  std::ostringstream serr;
  (void)RunCli({"par2", "verify", set_par}, sout, serr);

  const std::string output = sout.str();
  const std::string expected = "Target: \"a.bin\" - is a match for \"b.bin\".";
  if (output.find(expected) == std::string::npos)
  {
    std::cout << "  expected output to contain: " << expected << std::endl;
    return false;
  }
  return true;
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
    {"test_relative_searchpath_extra_dedup", test_relative_searchpath_extra_dedup},
    {"test_colliding_stripped_basename", test_colliding_stripped_basename},
    {"test_zero_byte_source_file", test_zero_byte_source_file},
    {"test_utf16_and_invalid_names", test_utf16_and_invalid_names},
    {"test_load_recovery_file_state_mutation", test_load_recovery_file_state_mutation},
    {"test_nonparity_inflates_blocksize", test_nonparity_inflates_blocksize},
    {"test_more_than_255_source_files", test_more_than_255_source_files},
    {"test_verify_wrong_match_name", test_verify_wrong_match_name},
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
    }
    std::cout << (passed ? "PASS: " : "FAIL: ") << tests[i].name << std::endl;
    if (!passed)
      ++failed;
  }

  std::cout << "Summary: " << (total - failed) << "/" << total << " passed, "
            << failed << " failed." << std::endl;
  return failed == 0 ? 0 : 1;
}
