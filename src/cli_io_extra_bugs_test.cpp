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
#include "commandline.h"

#include <par2/cli.h>
#include <par2/libpar2.h>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef _WIN32
#include <direct.h>
#include <process.h>
#include "utf8.h"
#else
#include <csignal>
#include <dirent.h>
#include <errno.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

using namespace par2;

namespace
{

enum TestStatus
{
  kPass = 0,
  kFail = 1,
  kSkip = 2
};

struct TestResult
{
  const char *name;
  TestStatus status;
  std::string detail;
};

int g_temp_counter = 0;

std::string JoinPath(const std::string &dir, const std::string &name)
{
  if (dir.empty())
    return name;
  const char last = dir.back();
  if (last == '/' || last == '\\')
    return dir + name;
  return dir + PATHSEP + name;
}

std::string CurrentWorkingDir()
{
#ifdef _WIN32
  wchar_t *wbuf = _wgetcwd(nullptr, 0);
  if (!wbuf)
    return std::string();
  std::string result;
  const bool ok = utf8::WideToUtf8(wbuf, result);
  free(wbuf);
  return ok ? result : std::string();
#else
  std::vector<char> buf(1024);
  for (;;)
  {
    if (getcwd(buf.data(), buf.size()))
      return std::string(buf.data());
    if (errno != ERANGE || buf.size() >= (1u << 20))
      return std::string();
    buf.resize(buf.size() * 2);
  }
#endif
}

bool ChangeWorkingDir(const std::string &path)
{
#ifdef _WIN32
  std::wstring wpath;
  return utf8::Utf8ToWide(path, wpath) && _wchdir(wpath.c_str()) == 0;
#else
  return chdir(path.c_str()) == 0;
#endif
}

bool MakeDir(const std::string &path)
{
#ifdef _WIN32
  std::wstring wpath;
  return utf8::Utf8ToWide(path, wpath) && CreateDirectoryW(wpath.c_str(), nullptr) != 0;
#else
  return mkdir(path.c_str(), 0755) == 0;
#endif
}

bool RemoveFile(const std::string &path)
{
#ifdef _WIN32
  std::wstring wpath;
  return utf8::Utf8ToWide(path, wpath) && DeleteFileW(wpath.c_str()) != 0;
#else
  return unlink(path.c_str()) == 0;
#endif
}

void RemoveTree(const std::string &path)
{
  if (path.empty())
    return;

#ifdef _WIN32
  std::wstring wpath;
  if (!utf8::Utf8ToWide(path, wpath))
    return;

  const DWORD attrs = GetFileAttributesW(wpath.c_str());
  if (attrs == INVALID_FILE_ATTRIBUTES)
    return;

  if ((attrs & FILE_ATTRIBUTE_DIRECTORY) && !(attrs & FILE_ATTRIBUTE_REPARSE_POINT))
  {
    std::wstring pattern = wpath;
    if (!pattern.empty() && pattern.back() != L'\\' && pattern.back() != L'/')
      pattern += L'\\';
    pattern += L'*';

    WIN32_FIND_DATAW fd;
    HANDLE h = FindFirstFileW(pattern.c_str(), &fd);
    if (h != INVALID_HANDLE_VALUE)
    {
      do
      {
        const std::wstring name = fd.cFileName;
        if (name == L"." || name == L"..")
          continue;
        std::string child_utf8;
        if (utf8::WideToUtf8(name, child_utf8))
          RemoveTree(JoinPath(path, child_utf8));
      } while (FindNextFileW(h, &fd));
      FindClose(h);
    }
    RemoveDirectoryW(wpath.c_str());
  }
  else if (attrs & FILE_ATTRIBUTE_DIRECTORY)
  {
    RemoveDirectoryW(wpath.c_str());
  }
  else
  {
    DeleteFileW(wpath.c_str());
  }
#else
  struct stat st;
  if (lstat(path.c_str(), &st) != 0)
    return;

  if (S_ISDIR(st.st_mode))
  {
    DIR *dirp = opendir(path.c_str());
    if (dirp)
    {
      struct dirent *d;
      while ((d = readdir(dirp)) != nullptr)
      {
        const std::string name = d->d_name;
        if (name == "." || name == "..")
          continue;
        RemoveTree(path + "/" + name);
      }
      closedir(dirp);
    }
    rmdir(path.c_str());
  }
  else
  {
    unlink(path.c_str());
  }
#endif
}

class TempDir
{
public:
  explicit TempDir(const std::string &tag)
  : valid_(false)
  {
#ifdef _WIN32
    wchar_t tempbase[MAX_PATH];
    const DWORD len = GetTempPathW(MAX_PATH, tempbase);
    if (len == 0 || len >= MAX_PATH)
      return;
    std::string base;
    if (!utf8::WideToUtf8(tempbase, base))
      return;
    const unsigned long pid = static_cast<unsigned long>(_getpid());
    for (int attempt = 0; attempt < 32; ++attempt)
    {
      std::ostringstream oss;
      oss << "par2_cli_io_extra_" << tag << "_" << pid << "_" << (++g_temp_counter);
      const std::string candidate = JoinPath(base, oss.str());
      if (MakeDir(candidate))
      {
        path_ = candidate;
        valid_ = true;
        return;
      }
    }
#else
    (void)g_temp_counter;
    const char *envtmp = std::getenv("TMPDIR");
    std::string base = (envtmp && envtmp[0] != '\0') ? envtmp : "/tmp";
    while (base.size() > 1 && base.back() == '/')
      base.pop_back();
    std::string tmpl = base + "/par2_cli_io_extra_" + tag + "_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    char *created = mkdtemp(buf.data());
    if (created)
    {
      path_ = created;
      valid_ = true;
    }
#endif
  }

  ~TempDir()
  {
    if (valid_)
      RemoveTree(path_);
  }

  TempDir(const TempDir &) = delete;
  TempDir &operator=(const TempDir &) = delete;

  bool valid() const { return valid_; }
  const std::string &path() const { return path_; }

private:
  std::string path_;
  bool valid_;
};

class ScopedCwd
{
public:
  explicit ScopedCwd(const std::string &target)
  : orig_(CurrentWorkingDir())
  , valid_(false)
  {
    if (!orig_.empty() && ChangeWorkingDir(target))
      valid_ = true;
  }

  ~ScopedCwd()
  {
    if (!orig_.empty())
      ChangeWorkingDir(orig_);
  }

  ScopedCwd(const ScopedCwd &) = delete;
  ScopedCwd &operator=(const ScopedCwd &) = delete;

  bool valid() const { return valid_; }

private:
  std::string orig_;
  bool valid_;
};

bool WriteTestFile(const std::string &path, const void *data, size_t size)
{
  DiskFile df;
  if (!df.Create(path, static_cast<u64>(size)))
    return false;
  const bool ok = (size == 0) || df.Write(0, data, size);
  const bool closed = df.Close();
  return ok && closed;
}

bool WriteTestTextFile(const std::string &path, const std::string &text)
{
  return WriteTestFile(path, text.data(), text.size());
}

bool WritePatternFile(const std::string &path, size_t size, u32 seed)
{
  std::vector<u8> data(size);
  u32 state = seed;
  for (size_t i = 0; i < size; ++i)
  {
    state = state * 1664525u + 1013904223u;
    data[i] = static_cast<u8>(state >> 24);
  }
  return WriteTestFile(path, data.data(), data.size());
}

Result CreateSimpleSet(const std::string &basepath,
                       const std::string &source_file,
                       const std::string &par_path,
                       u64 blocksize,
                       u32 recovery_blocks)
{
  Par2Creator creator(basepath);
  creator.SetSourceFiles({source_file});
  creator.SetBlockSize(blocksize);
  creator.SetRecoveryBlockCount(recovery_blocks);
  creator.SetRecoveryFileScheme(scUniform, 1);
  return creator.Create(par_path);
}

#ifndef _WIN32
void WriteAll(int fd, const char *data, size_t len)
{
  size_t off = 0;
  while (off < len)
  {
    const ssize_t n = write(fd, data + off, len - off);
    if (n <= 0)
      break;
    off += static_cast<size_t>(n);
  }
}

std::string ReadAll(int fd)
{
  std::string out;
  char buf[256];
  for (;;)
  {
    const ssize_t n = read(fd, buf, sizeof(buf));
    if (n <= 0)
      break;
    out.append(buf, static_cast<size_t>(n));
    if (out.size() > 4096)
      break;
  }
  return out;
}
#endif

// 1. Corrupt PAR1 file with -p returns eSuccess and deletes the file.
TestResult test_par1_corrupt_purge_deletes()
{
  TestResult r = {"1_par1_corrupt_purge_deletes", kFail, ""};

  TempDir tmp("par1_purge");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string path = JoinPath(tmp.path(), "corrupt.par");
  if (!WriteTestTextFile(path, "NOT A VALID PAR1"))
  {
    r.detail = "failed to write corrupt.par";
    return r;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  const char *argv[] = {"par2", "verify", "-p", path.c_str()};
  const Result rc = run(4, argv, sout, serr);
  const bool exists = DiskFile::FileExists(path);

  if (rc != eInsufficientCriticalData || !exists)
  {
    std::ostringstream oss;
    oss << "expected rc=" << static_cast<int>(eInsufficientCriticalData)
        << " (eInsufficientCriticalData) and corrupt.par preserved, got rc="
        << static_cast<int>(rc)
        << ", exists=" << (exists ? "true" : "false");
    r.detail = oss.str();
    return r;
  }

  r.status = kPass;
  return r;
}

// 2. POSIX DiskFile::Open opens directories without checking S_ISDIR.
TestResult test_posix_diskfile_open_directory()
{
  TestResult r = {"2_posix_diskfile_open_directory", kFail, ""};
#ifdef _WIN32
  r.status = kSkip;
  r.detail = "POSIX-only test";
  return r;
#else
  std::ostringstream errs;
  bool ok = true;

  // 2A: Repair replaces directory foo/ by renaming it to foo.1/.
  {
    TempDir tmp("dir_repair");
    if (!tmp.valid())
    {
      ok = false;
      errs << "2A: failed to create temp directory; ";
    }
    else
    {
      const std::string foo_path = JoinPath(tmp.path(), "foo");
      const std::string foo1_path = JoinPath(tmp.path(), "foo.1");
      const std::string set_path = JoinPath(tmp.path(), "set.par2");
      const std::string important_path = JoinPath(foo_path, "important.txt");

      if (!WritePatternFile(foo_path, 4096, 0x11223344u))
      {
        ok = false;
        errs << "2A: failed to write foo; ";
      }
      else if (CreateSimpleSet(tmp.path(), foo_path, set_path, 512, 8) != eSuccess)
      {
        ok = false;
        errs << "2A: CreateSimpleSet failed; ";
      }
      else if (!RemoveFile(foo_path) || !MakeDir(foo_path) ||
               !WriteTestTextFile(important_path, "do not rename this directory\n"))
      {
        ok = false;
        errs << "2A: failed to replace foo with directory; ";
      }
      else
      {
        Par2Verifier verifier(tmp.path());
        const Result add_rc = verifier.AddPar2File(set_path, true);
        const Result verify_rc = (add_rc == eSuccess) ? verifier.Verify() : add_rc;
        const Result repair_rc =
          (verify_rc == eRepairPossible) ? verifier.Repair(true) : verify_rc;

        const bool foo_still_dir = DiskFile::DirectoryExists(foo_path);
        const bool foo1_created = DiskFile::DirectoryExists(foo1_path);
        const bool important_exists = DiskFile::FileExists(important_path);

        if (repair_rc == eSuccess || !foo_still_dir || foo1_created || !important_exists)
        {
          ok = false;
          errs << "2A: expected Repair to fail and leave foo/ intact, got add_rc="
               << static_cast<int>(add_rc)
               << ", verify_rc=" << static_cast<int>(verify_rc)
               << ", repair_rc=" << static_cast<int>(repair_rc)
               << ", foo_dir=" << (foo_still_dir ? "true" : "false")
               << ", foo1_dir=" << (foo1_created ? "true" : "false")
               << ", important_exists=" << (important_exists ? "true" : "false")
               << "; ";
        }
      }
    }
  }

  // 2B: Par2Creator accepts a directory as a source file.
  {
    TempDir tmp("dir_create");
    if (!tmp.valid())
    {
      ok = false;
      errs << "2B: failed to create temp directory; ";
    }
    else
    {
      const std::string dir_path = JoinPath(tmp.path(), "subdir");
      const std::string out_path = JoinPath(tmp.path(), "out.par2");

      if (!MakeDir(dir_path))
      {
        ok = false;
        errs << "2B: failed to create subdir; ";
      }
      else
      {
        Par2Creator creator(tmp.path());
        creator.SetSourceFiles({dir_path});
        creator.SetBlockSize(512);
        creator.SetRecoveryBlockCount(1);
        const Result create_rc = creator.Create(out_path);
        if (create_rc == eSuccess)
        {
          ok = false;
          errs << "2B: expected Create to fail for directory source, got eSuccess; ";
        }
      }
    }
  }

  r.status = ok ? kPass : kFail;
  r.detail = errs.str();
  return r;
#endif
}

// 3. LoadPacketsFromOtherFiles loads unrelated sets and -p purges them.
TestResult test_load_other_files_and_purge_foreign()
{
  TestResult r = {"3_load_other_files_and_purge_foreign", kFail, ""};
  std::ostringstream errs;
  bool ok = true;

  // 3A: archive.v.par2 strips ".v" and purges archive.unrelated.par2.
  {
    TempDir tmp("foreign_3a");
    if (!tmp.valid())
    {
      ok = false;
      errs << "3A: failed to create temp directory; ";
    }
    else
    {
      const std::string f1 = JoinPath(tmp.path(), "f1.bin");
      const std::string f2 = JoinPath(tmp.path(), "f2.bin");
      const std::string archive_v = JoinPath(tmp.path(), "archive.v.par2");
      const std::string archive_unrelated = JoinPath(tmp.path(), "archive.unrelated.par2");

      if (!WritePatternFile(f1, 2048, 0x01020304u) ||
          !WritePatternFile(f2, 2048, 0x05060708u) ||
          CreateSimpleSet(tmp.path(), f1, archive_v, 512, 1) != eSuccess ||
          CreateSimpleSet(tmp.path(), f2, archive_unrelated, 512, 1) != eSuccess)
      {
        ok = false;
        errs << "3A: failed to create test sets; ";
      }
      else
      {
        std::ostringstream sout;
        std::ostringstream serr;
        const char *argv[] = {"par2", "verify", "-p", archive_v.c_str()};
        const Result rc = run(4, argv, sout, serr);
        const bool still_exists = DiskFile::FileExists(archive_unrelated);
        if (!still_exists)
        {
          ok = false;
          errs << "3A: archive.unrelated.par2 was purged (rc=" << static_cast<int>(rc) << "); ";
        }
      }
    }
  }

  // 3B: archive.par2 loads and purges unrelated archive.other.par2.
  {
    TempDir tmp("foreign_3b");
    if (!tmp.valid())
    {
      ok = false;
      errs << "3B: failed to create temp directory; ";
    }
    else
    {
      const std::string f1 = JoinPath(tmp.path(), "f1.bin");
      const std::string f2 = JoinPath(tmp.path(), "f2.bin");
      const std::string archive = JoinPath(tmp.path(), "archive.par2");
      const std::string archive_other = JoinPath(tmp.path(), "archive.other.par2");

      if (!WritePatternFile(f1, 2048, 0x11121314u) ||
          !WritePatternFile(f2, 2048, 0x15161718u) ||
          CreateSimpleSet(tmp.path(), f1, archive, 512, 1) != eSuccess ||
          CreateSimpleSet(tmp.path(), f2, archive_other, 512, 1) != eSuccess)
      {
        ok = false;
        errs << "3B: failed to create test sets; ";
      }
      else
      {
        std::ostringstream sout;
        std::ostringstream serr;
        const char *argv[] = {"par2", "verify", "-p", archive.c_str()};
        const Result rc = run(4, argv, sout, serr);
        const bool still_exists = DiskFile::FileExists(archive_other);
        if (!still_exists)
        {
          ok = false;
          errs << "3B: archive.other.par2 was purged (rc=" << static_cast<int>(rc) << "); ";
        }
      }
    }
  }

  // 3C: AddPar2File("movie.2026.mkv", true) strips to "movie" and loads movie.2025.par2.
  {
    TempDir tmp("foreign_3c");
    if (!tmp.valid())
    {
      ok = false;
      errs << "3C: failed to create temp directory; ";
    }
    else
    {
      const std::string b = JoinPath(tmp.path(), "b.bin");
      const std::string movie_2025 = JoinPath(tmp.path(), "movie.2025.par2");
      const std::string movie_2026 = JoinPath(tmp.path(), "movie.2026.mkv");

      if (!WritePatternFile(b, 2048, 0x21222324u) ||
          CreateSimpleSet(tmp.path(), b, movie_2025, 512, 1) != eSuccess)
      {
        ok = false;
        errs << "3C: failed to create movie.2025.par2; ";
      }
      else
      {
        Par2Verifier verifier(tmp.path());
        const Result rc = verifier.AddPar2File(movie_2026, true);
        if (rc != eFileIOError)
        {
          ok = false;
          errs << "3C: expected AddPar2File(movie.2026.mkv, true) to return eFileIOError ("
               << static_cast<int>(eFileIOError) << "), got " << static_cast<int>(rc) << "; ";
        }
      }
    }
  }

  r.status = ok ? kPass : kFail;
  r.detail = errs.str();
  return r;
}

// 4. Par2Creator blocksize overflow causes SIGFPE with scLimited.
TestResult test_creator_blocksize_overflow_sigfpe()
{
  TestResult r = {"4_creator_blocksize_overflow_sigfpe", kFail, ""};

  TempDir tmp("sigfpe");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string src_path = JoinPath(tmp.path(), "five.bin");
  const std::string out_path = JoinPath(tmp.path(), "overflow.par2");
  if (!WriteTestTextFile(src_path, "12345"))
  {
    r.detail = "failed to write 5-byte source file";
    return r;
  }

#ifndef _WIN32
  std::cout.flush();
  std::cerr.flush();
  std::fflush(stdout);
  std::fflush(stderr);

  int pipefd[2] = {-1, -1};
  if (pipe(pipefd) != 0)
  {
    r.detail = "pipe() failed";
    return r;
  }

  const pid_t pid = fork();
  if (pid < 0)
  {
    close(pipefd[0]);
    close(pipefd[1]);
    r.detail = "fork() failed";
    return r;
  }

  if (pid == 0)
  {
    close(pipefd[0]);
    alarm(5);

    Par2Creator creator(tmp.path());
    creator.SetSourceFiles({src_path});
    creator.SetBlockSize(~static_cast<u64>(3));
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scLimited);
    const Result rc = creator.Create(out_path);

    std::ostringstream oss;
    oss << static_cast<int>(rc);
    const std::string payload = oss.str();
    WriteAll(pipefd[1], payload.data(), payload.size());
    close(pipefd[1]);

    std::fflush(stdout);
    std::fflush(stderr);
    _exit(rc == eInvalidCommandLineArguments ? 0 : 1);
  }

  close(pipefd[1]);
  const std::string payload = ReadAll(pipefd[0]);
  close(pipefd[0]);

  int status = 0;
  const pid_t waited = waitpid(pid, &status, 0);
  if (waited != pid)
  {
    r.detail = "waitpid() failed";
    return r;
  }

  if (WIFSIGNALED(status))
  {
    const int sig = WTERMSIG(status);
    std::ostringstream oss;
    oss << "child terminated by signal " << sig;
    if (sig == SIGFPE)
      oss << " (SIGFPE)";
    else if (sig == SIGALRM)
      oss << " (SIGALRM timeout)";
    r.detail = oss.str();
    return r;
  }

  if (WIFEXITED(status) && WEXITSTATUS(status) == 0)
  {
    r.status = kPass;
    return r;
  }

  std::ostringstream oss;
  oss << "expected eInvalidCommandLineArguments ("
      << static_cast<int>(eInvalidCommandLineArguments)
      << "), child returned rc=" << (payload.empty() ? "<none>" : payload);
  if (WIFEXITED(status))
    oss << " (exit " << WEXITSTATUS(status) << ")";
  r.detail = oss.str();
  return r;
#else
  Par2Creator creator(tmp.path());
  creator.SetSourceFiles({src_path});
  creator.SetBlockSize(~static_cast<u64>(3));
  creator.SetRecoveryBlockCount(1);
  creator.SetRecoveryFileScheme(scLimited);
  const Result rc = creator.Create(out_path);
  if (rc != eInvalidCommandLineArguments)
  {
    std::ostringstream oss;
    oss << "expected eInvalidCommandLineArguments ("
        << static_cast<int>(eInvalidCommandLineArguments)
        << "), got " << static_cast<int>(rc);
    r.detail = oss.str();
    return r;
  }
  r.status = kPass;
  return r;
#endif
}

// 5. CommandLine default minblocksize fails with > 32768 blocks for many tiny files.
TestResult test_commandline_default_minblocksize_dead()
{
  TestResult r = {"5_commandline_default_minblocksize_dead", kFail, ""};

  const auto t_start = std::chrono::steady_clock::now();

  TempDir tmp("minblock");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    r.detail = "failed to enter temp directory";
    return r;
  }

  const int kSmallFileCount = 31000;
  const int kFilesPerDir = 1000;
  const int kDirCount = (kSmallFileCount + kFilesPerDir - 1) / kFilesPerDir;
  const size_t kBigFileSize = 500000;

  std::string filelist;
  filelist.reserve(static_cast<size_t>(kSmallFileCount) * 14u + 32u);

  const char one_byte = 'x';
  int created = 0;
  for (int d = 0; d < kDirCount && created < kSmallFileCount; ++d)
  {
    std::ostringstream dname;
    dname << "d" << std::setw(2) << std::setfill('0') << d;
    const std::string dir = dname.str();
    if (!MakeDir(dir))
    {
      r.detail = "failed to create subdirectory " + dir;
      return r;
    }

    for (int i = 0; i < kFilesPerDir && created < kSmallFileCount; ++i, ++created)
    {
      std::ostringstream fname;
      fname << dir << PATHSEP << "f" << std::setw(3) << std::setfill('0') << i;
      const std::string rel = fname.str();
      if (!WriteTestFile(rel, &one_byte, 1))
      {
        r.detail = "failed to create small file " + rel;
        return r;
      }
      filelist += rel;
      filelist.push_back('\n');
    }
  }

  const std::string big_name = "big.bin";
  {
    std::vector<u8> big(kBigFileSize, 0x42u);
    if (!WriteTestFile(big_name, big.data(), big.size()))
    {
      r.detail = "failed to create big.bin";
      return r;
    }
  }
  filelist += big_name;
  filelist.push_back('\n');

  const std::string list_name = "files.txt";
  if (!WriteTestTextFile(list_name, filelist))
  {
    r.detail = "failed to write files.txt";
    return r;
  }

  const auto t_parse_start = std::chrono::steady_clock::now();

  std::ostringstream sout;
  std::ostringstream serr;
  CommandLine cl(sout, serr);
  const std::string at_list = "@" + list_name;
  const char *argv[] = {"par2", "create", "out.par2", at_list.c_str()};
  const bool ok = cl.Parse(4, argv);

  const auto t_end = std::chrono::steady_clock::now();
  const double setup_ms =
    std::chrono::duration<double, std::milli>(t_parse_start - t_start).count();
  const double parse_ms =
    std::chrono::duration<double, std::milli>(t_end - t_parse_start).count();
  const double total_ms =
    std::chrono::duration<double, std::milli>(t_end - t_start).count();

  std::string err_line = serr.str();
  while (!err_line.empty() && (err_line.back() == '\n' || err_line.back() == '\r'))
    err_line.pop_back();

  std::ostringstream timing;
  timing << std::fixed << std::setprecision(1)
         << "[setup=" << setup_ms << "ms parse=" << parse_ms
         << "ms total=" << total_ms << "ms]";

  if (!ok || cl.GetSourceBlockCount() > 32768u)
  {
    std::ostringstream oss;
    oss << "expected Parse=true and sourceblockcount<=32768, got ok="
        << (ok ? "true" : "false")
        << ", blocksize=" << cl.GetBlockSize()
        << ", sourceblockcount=" << cl.GetSourceBlockCount();
    if (!err_line.empty())
      oss << ", stderr=\"" << err_line << "\"";
    oss << " " << timing.str();
    r.detail = oss.str();
    return r;
  }

  r.status = kPass;
  r.detail = timing.str();
  return r;
}

// 6. DiskFile::SplitRelativeFilename erases basepath length without checking prefix.
TestResult test_split_relative_filename_outside_basepath()
{
  TestResult r = {"6_split_relative_filename_outside_basepath", kFail, ""};

  std::string out1;
  DiskFile::SplitRelativeFilename("/tmp/outside/important.bin", "/tmp/base_dir/", out1);

  std::string out2;
  DiskFile::SplitRelativeFilename("/tmp/a.bin", "/tmp/very_long_basepath_directory/", out2);

  if (out1 != "/tmp/outside/important.bin" || out2 != "/tmp/a.bin")
  {
    std::ostringstream oss;
    oss << "out1=\"" << out1 << "\" (expected \"/tmp/outside/important.bin\"), "
        << "out2=\"" << out2 << "\" (expected \"/tmp/a.bin\")";
    r.detail = oss.str();
    return r;
  }

  r.status = kPass;
  return r;
}

} // namespace

int main()
{
  const TestResult results[] = {
    test_par1_corrupt_purge_deletes(),
    test_posix_diskfile_open_directory(),
    test_load_other_files_and_purge_foreign(),
    test_creator_blocksize_overflow_sigfpe(),
    test_commandline_default_minblocksize_dead(),
    test_split_relative_filename_outside_basepath(),
  };

  int passed = 0;
  int failed = 0;
  int skipped = 0;

  for (size_t i = 0; i < sizeof(results) / sizeof(results[0]); ++i)
  {
    const TestResult &res = results[i];
    if (res.status == kPass)
    {
      std::cout << "PASS: " << res.name;
      if (!res.detail.empty())
        std::cout << " " << res.detail;
      std::cout << std::endl;
      ++passed;
    }
    else if (res.status == kSkip)
    {
      std::cout << "SKIP: " << res.name;
      if (!res.detail.empty())
        std::cout << " (" << res.detail << ")";
      std::cout << std::endl;
      ++skipped;
    }
    else
    {
      std::cout << "FAIL: " << res.name;
      if (!res.detail.empty())
        std::cout << " - " << res.detail;
      std::cout << std::endl;
      ++failed;
    }
    std::cout.flush();
    std::cerr.flush();
  }

  std::cout << "Summary: " << passed << " passed, " << failed << " failed, "
            << skipped << " skipped" << std::endl;
  return failed > 0 ? 1 : 0;
}
