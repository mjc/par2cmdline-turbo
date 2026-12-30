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
#include "containerlimits.h"

#include <cstring>
#include <iostream>
#include <list>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#ifdef _WIN32
#include <direct.h>
#include <process.h>
#include "utf8.h"
#else
#include <dirent.h>
#include <errno.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

using namespace par2;

namespace
{

enum TestResult
{
  kPass = 0,
  kFail = 1,
  kSkip = 2
};

int g_temp_counter = 0;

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
          RemoveTree(path + PATHSEP + child_utf8);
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

class ScopedTempDir
{
public:
  explicit ScopedTempDir(const std::string &tag)
  : valid_(false)
  {
    const std::string base = CurrentWorkingDir();
    if (base.empty())
      return;

#ifdef _WIN32
    const unsigned long pid = static_cast<unsigned long>(_getpid());
#else
    const unsigned long pid = static_cast<unsigned long>(getpid());
#endif
    std::ostringstream name;
    name << "cli_diskio_bugs_" << tag << "_" << pid << "_" << (++g_temp_counter);
    path_ = base + PATHSEP + name.str();
    if (MakeDir(path_))
      valid_ = true;
  }

  ~ScopedTempDir()
  {
    if (valid_)
      RemoveTree(path_);
  }

  ScopedTempDir(const ScopedTempDir &) = delete;
  ScopedTempDir &operator=(const ScopedTempDir &) = delete;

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

class ScopedCinRedirect
{
public:
  explicit ScopedCinRedirect(std::istream &replacement)
  : orig_(std::cin.rdbuf(replacement.rdbuf()))
  {
  }

  ~ScopedCinRedirect()
  {
    std::cin.rdbuf(orig_);
  }

  ScopedCinRedirect(const ScopedCinRedirect &) = delete;
  ScopedCinRedirect &operator=(const ScopedCinRedirect &) = delete;

private:
  std::streambuf *orig_;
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

bool EndsWith(const std::string &value, const std::string &suffix)
{
  return value.size() >= suffix.size() &&
         value.compare(value.size() - suffix.size(), suffix.size(), suffix) == 0;
}

// 1. ComputeRecoveryBlockCountFromRedundancy / CommandLine::ComputeRecoveryBlockCount u32 overflow
TestResult test_redundancy_overflow()
{
  const u32 direct = ComputeRecoveryBlockCountFromRedundancy(100u, 42949673u);

  u32 recoveryblockcount = 0;
  std::ostringstream serr;
  const bool ok = CommandLine::ComputeRecoveryBlockCount(serr,
                                                         &recoveryblockcount,
                                                         100u,
                                                         4u,
                                                         0u,
                                                         scVariable,
                                                         0u,
                                                         false,
                                                         42949673u,
                                                         0u,
                                                         40u,
                                                         0u);
  if (ok || direct < 65536u)
  {
    std::cerr << "  expected !ok and non-wrapping direct count (>= 65536), got ok="
              << (ok ? "true" : "false")
              << ", recoveryblockcount=" << recoveryblockcount
              << ", direct=" << direct << std::endl;
    return kFail;
  }
  return kPass;
}

// 2. CommandLine::SetParFilename accepts existing non-PAR file with a dot
TestResult test_set_par_filename_non_par()
{
  ScopedTempDir tmp("setpar");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  if (!WriteTestTextFile("archive.zip", "not a par2 file\n") ||
      !WriteTestTextFile("foo.par2", "dummy par2 file\n"))
  {
    std::cerr << "  failed to create test files" << std::endl;
    return kFail;
  }

  std::ostringstream sout1, serr1;
  CommandLine cl1(sout1, serr1);
  const char *argv1[] = {"par2", "verify", "-a", "archive.zip", "foo.par2"};
  const bool ok1 = cl1.Parse(5, argv1);

  std::ostringstream sout2, serr2;
  CommandLine cl2(sout2, serr2);
  const char *argv2[] = {"par2", "verify", "archive.zip", "foo.par2"};
  const bool ok2 = cl2.Parse(4, argv2);

  if (ok1 || ok2)
  {
    std::cerr << "  expected Parse to fail for non-PAR archive.zip: "
              << "-a ok=" << (ok1 ? "true" : "false")
              << " (parfilename=\"" << cl1.GetParFilename() << "\"), "
              << "positional ok=" << (ok2 ? "true" : "false")
              << " (parfilename=\"" << cl2.GetParFilename() << "\")"
              << std::endl;
    return kFail;
  }
  return kPass;
}

// 3. Single-file create fallback skips IsUnderBasePath
TestResult test_create_fallback_basepath()
{
  ScopedTempDir tmp("fallback");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  if (!MakeDir("otherdir") || !WriteTestTextFile("input.txt", "outside basepath\n"))
  {
    std::cerr << "  failed to create test fixtures" << std::endl;
    return kFail;
  }

  std::ostringstream sout, serr;
  CommandLine cl(sout, serr);
  const char *argv[] = {"par2", "create", "-B", "otherdir", "input.txt"};
  const bool ok = cl.Parse(5, argv);

  if (ok)
  {
    std::cerr << "  expected Parse to reject input.txt outside -B otherdir, "
              << "got ok=true, basepath=\"" << cl.GetBasePath() << "\", "
              << "extrafiles.size()=" << cl.GetExtraFiles().size();
    if (!cl.GetExtraFiles().empty())
      std::cerr << ", extrafiles[0]=\"" << cl.GetExtraFiles()[0] << "\"";
    std::cerr << std::endl;
    return kFail;
  }
  return kPass;
}

// 4. "--" does not protect @<file> or bare @ from list-file parsing
TestResult test_double_dash_at_files()
{
  ScopedTempDir tmp("doubledash");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  if (!WriteTestTextFile("@input.txt", "literal at-prefixed file\n") ||
      !WriteTestTextFile("@", "literal bare at file\n") ||
      !WriteTestTextFile("decoy.txt", "decoy list entry\n"))
  {
    std::cerr << "  failed to create test files" << std::endl;
    return kFail;
  }

  bool failed = false;

  {
    std::ostringstream sout, serr;
    CommandLine cl(sout, serr);
    const char *argv[] = {"par2", "create", "foo.par2", "--", "@input.txt"};
    const bool ok = cl.Parse(5, argv);
    const std::string expected = DiskFile::GetCanonicalPathname("@input.txt");
    const std::vector<std::string> &extra = cl.GetExtraFiles();
    if (!ok || extra.size() != 1 || extra[0] != expected)
    {
      std::cerr << "  @input.txt after --: ok=" << (ok ? "true" : "false")
                << ", extrafiles.size()=" << extra.size();
      if (!extra.empty())
        std::cerr << ", extrafiles[0]=\"" << extra[0] << "\"";
      std::cerr << ", expected=\"" << expected << "\"" << std::endl;
      failed = true;
    }
  }

  {
    std::istringstream fake_stdin("decoy.txt\n");
    ScopedCinRedirect redirect(fake_stdin);
    std::ostringstream sout, serr;
    CommandLine cl(sout, serr);
    const char *argv[] = {"par2", "create", "foo2.par2", "--", "@"};
    const bool ok = cl.Parse(5, argv);
    const std::string expected = DiskFile::GetCanonicalPathname("@");
    const std::vector<std::string> &extra = cl.GetExtraFiles();
    if (!ok || extra.size() != 1 || extra[0] != expected)
    {
      std::cerr << "  bare @ after --: ok=" << (ok ? "true" : "false")
                << ", extrafiles.size()=" << extra.size();
      if (!extra.empty())
        std::cerr << ", extrafiles[0]=\"" << extra[0] << "\"";
      std::cerr << ", expected=\"" << expected << "\"" << std::endl;
      failed = true;
    }
  }

  return failed ? kFail : kPass;
}

// 5. LimitCpus concatenates cgroup v1 quota and period without whitespace
TestResult test_limit_cpus_cgroup_v1_no_newline()
{
  const std::map<std::string, std::string> files = {
    {"/proc/self/cgroup", "3:cpu,cpuacct:/\n"},
    {"/sys/fs/cgroup/cpu/cpu.cfs_quota_us", "300000"},
    {"/sys/fs/cgroup/cpu/cpu.cfs_period_us", "100000"},
  };
  const FileReader read = [&files](const std::string &path) {
    const auto it = files.find(path);
    return it != files.end() ? it->second : std::string();
  };

  const u32 cpus = LimitCpus(20u, read);
  if (cpus != 3u)
  {
    std::cerr << "  expected LimitCpus to return 3, got " << cpus << std::endl;
    return kFail;
  }
  return kPass;
}

// 6. DataBlock::ReadData unsigned underflow past EOF
TestResult test_datablock_read_past_eof()
{
  ScopedTempDir tmp("datablock");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  const char payload[10] = {'0', '1', '2', '3', '4', '5', '6', '7', '8', '9'};
  if (!WriteTestFile("short.bin", payload, sizeof(payload)))
  {
    std::cerr << "  failed to create short.bin" << std::endl;
    return kFail;
  }

  DiskFile file;
  if (!file.Open("short.bin") || file.FileSize() != 10u)
  {
    std::cerr << "  failed to open short.bin with size 10" << std::endl;
    return kFail;
  }

  DataBlock block;
  block.SetLocation(&file, 0u);
  block.SetLength(16u);

  u8 buf[4];
  std::memset(buf, 0xAA, sizeof(buf));
  const bool ok = block.ReadData(12u, sizeof(buf), buf);
  file.Close();

  bool zeroed = true;
  for (size_t i = 0; i < sizeof(buf); ++i)
  {
    if (buf[i] != 0)
      zeroed = false;
  }

  if (!ok || !zeroed)
  {
    std::cerr << "  expected ReadData(12, 4, buf) to return true and zero-fill buf, got ok="
              << (ok ? "true" : "false")
              << ", buf=[" << std::hex
              << static_cast<unsigned int>(buf[0]) << ","
              << static_cast<unsigned int>(buf[1]) << ","
              << static_cast<unsigned int>(buf[2]) << ","
              << static_cast<unsigned int>(buf[3]) << std::dec << "]"
              << std::endl;
    return kFail;
  }
  return kPass;
}

// 7. FilenameMatcher::ResolveDirectory fails for single-component relative dir of length <= 2
TestResult test_filenamematcher_short_relative_dir()
{
  ScopedTempDir tmp("matcher");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  const std::string nfd_dir = "\x65\xcc\x81";
  const std::string nfc_dir = "\xc3\xa9";
  if (!MakeDir(nfd_dir))
  {
    std::cerr << "  failed to create NFD directory" << std::endl;
    return kFail;
  }

  if (DiskFile::DirectoryExists(nfc_dir))
  {
    std::cout << "  skipping: filesystem treats NFC and NFD directory names as identical" << std::endl;
    return kSkip;
  }

  if (!WriteTestTextFile(nfd_dir + PATHSEP + "plain.bin", "payload"))
  {
    std::cerr << "  failed to create plain.bin inside NFD directory" << std::endl;
    return kFail;
  }

  FilenameMatcher matcher;
  const std::string target = nfc_dir + PATHSEP + "plain.bin";
  const std::string resolved = matcher.Resolve(target);
  if (resolved.empty())
  {
    std::cerr << "  expected non-empty Resolve() result for NFC dir/plain.bin, got empty string"
              << std::endl;
    return kFail;
  }
  return kPass;
}

// 8. DiskFile::CreateParentDirectory fails with EEXIST on doubled separator
TestResult test_create_parent_dir_double_sep()
{
  ScopedTempDir tmp("cpd");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  const std::string pathname = std::string("tmp_cpd_dir") + PATHSEP + PATHSEP + "file.txt";
  DiskFile df;
  const bool ok = df.CreateParentDirectory(pathname);
  if (!ok)
  {
    std::cerr << "  expected CreateParentDirectory(\"tmp_cpd_dir//file.txt\") to return true, got false"
              << std::endl;
    return kFail;
  }
  if (!DiskFile::DirectoryExists("tmp_cpd_dir"))
  {
    std::cerr << "  expected tmp_cpd_dir to exist after CreateParentDirectory" << std::endl;
    return kFail;
  }
  return kPass;
}

// 9. POSIX DiskFile::SplitFilename and CreateParentDirectory treat backslash as separator
TestResult test_posix_backslash_filename()
{
#ifdef _WIN32
  std::cout << "  skipping: POSIX-only test" << std::endl;
  return kSkip;
#else
  ScopedTempDir tmp("backslash");
  if (!tmp.valid())
  {
    std::cerr << "  failed to create temp directory" << std::endl;
    return kFail;
  }
  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    std::cerr << "  failed to enter temp directory" << std::endl;
    return kFail;
  }

  std::string path;
  std::string name;
  DiskFile::SplitFilename("foo\\bar.txt", path, name);

  DiskFile df;
  const bool cpd_ok = df.CreateParentDirectory("foo\\bar.txt");
  const bool foo_created = DiskFile::DirectoryExists("foo");

  if (path != "./" || name != "foo\\bar.txt" || !cpd_ok || foo_created)
  {
    std::cerr << "  expected path=\"./\", name=\"foo\\\\bar.txt\", cpd_ok=true, foo_created=false; "
              << "got path=\"" << path << "\", name=\"" << name << "\", "
              << "cpd_ok=" << (cpd_ok ? "true" : "false") << ", "
              << "foo_created=" << (foo_created ? "true" : "false")
              << std::endl;
    return kFail;
  }
  return kPass;
#endif
}

// 10. POSIX DiskFile::GetCanonicalPathname does not normalize absolute paths or trailing . / ..
TestResult test_posix_canonical_pathname()
{
#ifdef _WIN32
  std::cout << "  skipping: POSIX-only test" << std::endl;
  return kSkip;
#else
  const std::string c1 = DiskFile::GetCanonicalPathname("/tmp/a/../b");
  const std::string c2 = DiskFile::GetCanonicalPathname("a/.");
  const std::string c3 = DiskFile::GetCanonicalPathname("a/b/..");

  if (c1 != "/tmp/b" || !EndsWith(c2, "/a") || !EndsWith(c3, "/a"))
  {
    std::cerr << "  got \"/tmp/a/../b\" -> \"" << c1 << "\" (expected \"/tmp/b\"), "
              << "\"a/.\" -> \"" << c2 << "\" (expected suffix \"/a\"), "
              << "\"a/b/..\" -> \"" << c3 << "\" (expected suffix \"/a\")"
              << std::endl;
    return kFail;
  }
  return kPass;
#endif
}

// 11. DiskFile::FindFiles and DiskFile::FindDirectories on empty string (UB / ASan)
TestResult test_find_empty_path()
{
  // Move cleared heap strings so the callee retains the heap buffer instead of
  // copying into an SSO empty string, exposing *path.rbegin() under ASan.
  std::string empty_heap_files(128, 'x');
  empty_heap_files.clear();
  std::string empty_heap_dirs(128, 'x');
  empty_heap_dirs.clear();

  std::unique_ptr<std::list<std::string> > files =
    DiskFile::FindFiles(std::move(empty_heap_files), "*", false);
  std::unique_ptr<std::list<std::string> > dirs =
    DiskFile::FindDirectories(std::move(empty_heap_dirs));

  if (!files || !files->empty() || !dirs || !dirs->empty())
  {
    std::cerr << "  expected empty results, got files="
              << (files ? static_cast<long>(files->size()) : -1L)
              << ", dirs="
              << (dirs ? static_cast<long>(dirs->size()) : -1L)
              << std::endl;
    return kFail;
  }
  return kPass;
}

struct TestCase
{
  const char *name;
  TestResult (*fn)();
};

} // namespace

int main()
{
  const TestCase tests[] = {
    {"1_redundancy_overflow", test_redundancy_overflow},
    {"2_set_par_filename_non_par", test_set_par_filename_non_par},
    {"3_create_fallback_basepath", test_create_fallback_basepath},
    {"4_double_dash_at_files", test_double_dash_at_files},
    {"5_limit_cpus_cgroup_v1_no_newline", test_limit_cpus_cgroup_v1_no_newline},
    {"6_datablock_read_past_eof", test_datablock_read_past_eof},
    {"7_filenamematcher_short_relative_dir", test_filenamematcher_short_relative_dir},
    {"8_create_parent_dir_double_sep", test_create_parent_dir_double_sep},
    {"9_posix_backslash_filename", test_posix_backslash_filename},
    {"10_posix_canonical_pathname", test_posix_canonical_pathname},
    {"11_find_empty_path", test_find_empty_path},
  };

  int passed = 0;
  int failed = 0;
  int skipped = 0;

  for (size_t i = 0; i < sizeof(tests) / sizeof(tests[0]); ++i)
  {
    // Flush before every test, especially before the final UB test.
    std::cout.flush();
    std::cerr.flush();

    const TestResult res = tests[i].fn();
    if (res == kPass)
    {
      std::cout << "PASS: " << tests[i].name << std::endl;
      ++passed;
    }
    else if (res == kSkip)
    {
      std::cout << "SKIP: " << tests[i].name << std::endl;
      ++skipped;
    }
    else
    {
      std::cout << "FAIL: " << tests[i].name << std::endl;
      ++failed;
    }

    std::cout.flush();
    std::cerr.flush();
  }

  std::cout << "Summary: " << passed << " passed, " << failed << " failed, "
            << skipped << " skipped" << std::endl;
  return failed > 0 ? 1 : 0;
}
