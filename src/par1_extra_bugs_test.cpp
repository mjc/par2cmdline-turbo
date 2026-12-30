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
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

using namespace par2;

static_assert(sizeof(PAR1FILEHEADER) == 96, "PAR1FILEHEADER must be 96 bytes");
static_assert(sizeof(PAR1MAGIC) + 2 * sizeof(leu32) + sizeof(MD5Hash) == 32,
              "controlhash must cover bytes [32, size)");
static_assert(sizeof(PAR1FILEENTRY) == 56, "PAR1FILEENTRY fixed header must be 56 bytes");

static const u32 kFileVersion10 = 0x00010000;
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

  struct dirent *entry = 0;
  while ((entry = readdir(dir)) != 0)
  {
    if (std::strcmp(entry->d_name, ".") == 0 || std::strcmp(entry->d_name, "..") == 0)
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
    std::snprintf(buf, sizeof(buf), "par1_extra_%s_%d", tag, _getpid());
    std::wstring wbuf;
    if (utf8::Utf8ToWide(buf, wbuf) && _wmkdir(wbuf.c_str()) == 0)
      path = buf;
#else
    std::string tmpl = std::string("/tmp/par1_extra_") + tag + "_XXXXXX";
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

static MD5Hash ComputeMD5_16k(const std::vector<u8> &data)
{
  size_t len = data.size() < 16384 ? data.size() : 16384;
  return ComputeMD5(data.empty() ? 0 : data.data(), len);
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

static bool ReadBytes(const std::string &filename, std::vector<u8> &out)
{
  out.clear();
  DiskFile df;
  if (!df.Open(filename))
    return false;
  u64 filesize = df.FileSize();
  out.resize(static_cast<size_t>(filesize));
  if (filesize > 0 && !df.Read(0, out.data(), static_cast<size_t>(filesize)))
  {
    df.Close();
    out.clear();
    return false;
  }
  return df.Close();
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
  u32 state = 0x2468ace1u ^ (static_cast<u32>(seed) * 2654435761u);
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
                            const std::string &name)
{
  std::vector<u16> utf16name = AsciiToUtf16(name);
  u64 entrysize = sizeof(PAR1FILEENTRY) + utf16name.size() * sizeof(u16);
  size_t offset = filelist.size();
  filelist.resize(offset + static_cast<size_t>(entrysize), 0);

  PAR1FILEENTRY entry;
  entry.entrysize = entrysize;
  entry.status = status;
  entry.filesize = filesize;
  entry.hashfull = hashfull;
  entry.hash16k = hash16k;
  std::memcpy(filelist.data() + offset, &entry, sizeof(entry));

  for (size_t i = 0; i < utf16name.size(); ++i)
  {
    leu16 codeunit;
    codeunit = utf16name[i];
    std::memcpy(filelist.data() + offset + sizeof(PAR1FILEENTRY) + i * sizeof(u16),
                &codeunit,
                sizeof(codeunit));
  }
}

static std::vector<u8> BuildPar1Buffer(u64 volumenumber,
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
  header.programversion = kProgramVersionOther;
  header.sethash = ComputeMD5(filelist);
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

  MD5Hash control = ComputeMD5(buf.data() + offsetof(PAR1FILEHEADER, sethash),
                               buf.size() - offsetof(PAR1FILEHEADER, sethash));
  std::memcpy(buf.data() + offsetof(PAR1FILEHEADER, controlhash), &control, sizeof(control));

  return buf;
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

#ifndef _WIN32
static bool WriteAllFd(int fd, const void *data, size_t size)
{
  const char *p = static_cast<const char *>(data);
  size_t remaining = size;
  while (remaining > 0)
  {
    ssize_t n = write(fd, p, remaining);
    if (n <= 0)
    {
      if (n < 0 && errno == EINTR)
        continue;
      return false;
    }
    p += n;
    remaining -= static_cast<size_t>(n);
  }
  return true;
}

static std::string ReadAllFd(int fd)
{
  std::string out;
  char buf[512];
  for (;;)
  {
    ssize_t n = read(fd, buf, sizeof(buf));
    if (n > 0)
      out.append(buf, static_cast<size_t>(n));
    else if (n == 0)
      break;
    else if (errno != EINTR)
      break;
  }
  return out;
}
#endif

// Test 1: Relative searchpath bypasses diskfilemap dedup for extra files,
// causing a single file to match two identical entries and be renamed away.
static bool par1_relative_searchpath_extra_dedup(void)
{
  TempDir dir("reldedup");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  std::vector<u8> content = MakePatternData(128, 1);
  MD5Hash hashfull = ComputeMD5(content);
  MD5Hash hash16k = ComputeMD5_16k(content);

  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, content.size(), hashfull, hash16k, "a.bin");
  AppendFileEntry(filelist, INPARITYVOLUME, content.size(), hashfull, hash16k, "b.bin");

  std::vector<u8> par = BuildPar1Buffer(0, 2, filelist, 0, 0, std::vector<u8>());
  if (!WriteBytes(dir.Join("set.par"), par) || !WriteBytes(dir.Join("a.bin"), content))
  {
    std::cout << "  failed to write test fixtures" << std::endl;
    return false;
  }

  Result r = eLogicError;
  bool a_exists = false;
  bool b_exists = false;
  {
    CwdGuard cwd(dir.Path());
    if (!cwd.Active())
    {
      std::cout << "  failed to chdir into temp dir" << std::endl;
      return false;
    }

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
    std::cout << "  a.bin was deleted/renamed away (b.bin exists=" << (b_exists ? "true" : "false") << ")" << std::endl;
    ok = false;
  }
  return ok;
}

// Test 2: Non-parity entry (status=0) inflates blocksize, causing valid recovery
// volume set.p01 with parity sized to the largest INPARITYVOLUME file to be rejected.
static bool par1_nonparity_inflates_blocksize(void)
{
  TempDir dir("nonparity");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  std::vector<u8> a_data = MakePatternData(100, 2);
  std::vector<u8> big_data = MakePatternData(500, 3);

  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, a_data.size(), ComputeMD5(a_data), ComputeMD5_16k(a_data), "a.bin");
  AppendFileEntry(filelist, 0, big_data.size(), ComputeMD5(big_data), ComputeMD5_16k(big_data), "big_nonparity.bin");

  std::vector<u8> par = BuildPar1Buffer(0, 2, filelist, 0, 0, std::vector<u8>());
  // Volume 1 (exponent 0) over a single INPARITYVOLUME file equals a_data.
  u64 dataoffset = sizeof(PAR1FILEHEADER) + filelist.size();
  std::vector<u8> p01 = BuildPar1Buffer(1, 2, filelist, dataoffset, a_data.size(), a_data);

  std::string set_par = dir.Join("set.par");
  std::string set_p01 = dir.Join("set.p01");
  std::string a_path = dir.Join("a.bin");
  std::string big_path = dir.Join("big_nonparity.bin");

  if (!WriteBytes(set_par, par) ||
      !WriteBytes(set_p01, p01) ||
      !WriteBytes(big_path, big_data))
  {
    std::cout << "  failed to write test fixtures" << std::endl;
    return false;
  }

  // Ensure a.bin does not exist before repair.
  if (DiskFile::FileExists(a_path))
  {
    DiskFile df;
    if (df.Open(a_path))
    {
      df.Close();
      df.Delete();
    }
  }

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
  if (!ReadBytes(a_path, restored) || restored != a_data)
  {
    std::cout << "  a.bin was not restored with expected contents" << std::endl;
    ok = false;
  }

  return ok;
}

// Test 3: Two entries whose paths strip to the same basename ("dir1/a.bin" and
// "dir2/a.bin") collide during RenameTargetFiles, overwriting a.bin and hitting
// assert(success) in src/par1repairer.cpp.
static bool par1_colliding_stripped_basename_sigabrt(void)
{
  TempDir dir("collide");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  std::vector<u8> d1 = MakePatternData(64, 11);
  std::vector<u8> d2 = MakePatternData(64, 22);

  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, d1.size(), ComputeMD5(d1), ComputeMD5_16k(d1), "dir1/a.bin");
  AppendFileEntry(filelist, INPARITYVOLUME, d2.size(), ComputeMD5(d2), ComputeMD5_16k(d2), "dir2/a.bin");

  std::vector<u8> par = BuildPar1Buffer(0, 2, filelist, 0, 0, std::vector<u8>());
  std::string set_par = dir.Join("set.par");
  std::string e1_path = dir.Join("e1.bin");
  std::string e2_path = dir.Join("e2.bin");

  if (!WriteBytes(set_par, par) ||
      !WriteBytes(e1_path, d1) ||
      !WriteBytes(e2_path, d2))
  {
    std::cout << "  failed to write test fixtures" << std::endl;
    return false;
  }

  bool ok = true;

#ifndef _WIN32
  std::cout.flush();
  std::cerr.flush();
  std::fflush(stdout);
  std::fflush(stderr);

  int pipefd[2] = {-1, -1};
  if (pipe(pipefd) != 0)
  {
    std::cout << "  pipe() failed" << std::endl;
    return false;
  }

  pid_t pid = fork();
  if (pid < 0)
  {
    close(pipefd[0]);
    close(pipefd[1]);
    std::cout << "  fork() failed" << std::endl;
    return false;
  }

  if (pid == 0)
  {
    close(pipefd[0]);
    alarm(10);

    std::ostringstream sout;
    std::ostringstream serr;
    Result r = RunCli({"par2", "repair", set_par, e1_path, e2_path}, sout, serr);

    std::ostringstream msg;
    msg << "result=" << static_cast<int>(r);
    std::string payload = msg.str();
    (void)WriteAllFd(pipefd[1], payload.data(), payload.size());
    close(pipefd[1]);

    std::fflush(stdout);
    std::fflush(stderr);
    _exit(0);
  }

  close(pipefd[1]);
  std::string payload = ReadAllFd(pipefd[0]);
  close(pipefd[0]);

  int status = 0;
  if (waitpid(pid, &status, 0) != pid)
  {
    std::cout << "  waitpid() failed" << std::endl;
    return false;
  }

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
  else if (!payload.empty())
  {
    std::cout << "  child finished: " << payload << std::endl;
  }
#else
  std::ostringstream sout;
  std::ostringstream serr;
  Result r = RunCli({"par2", "repair", set_par, e1_path, e2_path}, sout, serr);
  (void)r;
#endif

  std::vector<u8> e1_after;
  if (!ReadBytes(e1_path, e1_after) || e1_after != d1)
  {
    std::cout << "  e1.bin data was destroyed or moved" << std::endl;
    ok = false;
  }

  return ok;
}

// Test 4: VerifyDataFile reports sourcefile->FileName() instead of match->FileName()
// when a target file holds the contents of another source file.
static bool par1_verify_wrong_match_name(void)
{
  TempDir dir("matchname");
  if (!dir.Valid())
  {
    std::cout << "  could not create temp dir" << std::endl;
    return false;
  }

  std::vector<u8> data_a = MakePatternData(80, 31);
  std::vector<u8> data_b = MakePatternData(80, 42);

  std::vector<u8> filelist;
  AppendFileEntry(filelist, INPARITYVOLUME, data_a.size(), ComputeMD5(data_a), ComputeMD5_16k(data_a), "a.bin");
  AppendFileEntry(filelist, INPARITYVOLUME, data_b.size(), ComputeMD5(data_b), ComputeMD5_16k(data_b), "b.bin");

  std::vector<u8> par = BuildPar1Buffer(0, 2, filelist, 0, 0, std::vector<u8>());
  std::string set_par = dir.Join("set.par");

  // Swap contents on disk: a.bin gets B and b.bin gets A.
  if (!WriteBytes(set_par, par) ||
      !WriteBytes(dir.Join("a.bin"), data_b) ||
      !WriteBytes(dir.Join("b.bin"), data_a))
  {
    std::cout << "  failed to write test fixtures" << std::endl;
    return false;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  (void)RunCli({"par2", "verify", set_par}, sout, serr);

  const std::string output = sout.str();
  const std::string expected = "Target: \"a.bin\" - is a match for \"b.bin\".";
  if (output.find(expected) == std::string::npos)
  {
    std::cout << "  expected output to contain: " << expected << std::endl;
    std::cout << "  actual output:" << std::endl;
    std::istringstream lines(output);
    std::string line;
    while (std::getline(lines, line))
      std::cout << "    " << line << std::endl;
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
    {"par1_relative_searchpath_extra_dedup", par1_relative_searchpath_extra_dedup},
    {"par1_nonparity_inflates_blocksize", par1_nonparity_inflates_blocksize},
    {"par1_colliding_stripped_basename_sigabrt", par1_colliding_stripped_basename_sigabrt},
    {"par1_verify_wrong_match_name", par1_verify_wrong_match_name},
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
    std::cout.flush();
  }

  std::cout << "Summary: " << (total - failed) << "/" << total << " passed, "
            << failed << " failed." << std::endl;
  return failed == 0 ? 0 : 1;
}
