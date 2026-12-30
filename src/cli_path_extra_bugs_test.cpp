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

#include <cstdio>
#include <cstdlib>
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
#include <dirent.h>
#include <errno.h>
#include <sys/stat.h>
#include <sys/types.h>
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

#ifdef _WIN32
int g_temp_counter = 0;
#endif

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
      oss << "par2_cli_path_extra_" << tag << "_" << pid << "_" << (++g_temp_counter);
      const std::string candidate = JoinPath(base, oss.str());
      if (MakeDir(candidate))
      {
        path_ = candidate;
        valid_ = true;
        return;
      }
    }
#else
    const char *envtmp = std::getenv("TMPDIR");
    std::string base = (envtmp && envtmp[0] != '\0') ? envtmp : "/tmp";
    while (base.size() > 1 && base.back() == '/')
      base.pop_back();
    std::string tmpl = base + "/par2_cli_path_extra_" + tag + "_XXXXXX";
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

#ifndef _WIN32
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

std::string EscapeNonAscii(const std::string &s)
{
  std::ostringstream oss;
  for (unsigned char c : s)
  {
    if (c >= 0x20 && c <= 0x7E)
    {
      oss << static_cast<char>(c);
    }
    else
    {
      oss << "\\x" << std::hex << std::uppercase << std::setw(2) << std::setfill('0')
          << static_cast<unsigned int>(c) << std::dec;
    }
  }
  return oss.str();
}
#endif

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

// 1. POSIX DiskFile::GetCanonicalPathname mishandles double slashes before "..".
TestResult test_posix_canonical_double_slash_dotdot()
{
  TestResult r = {"1_posix_canonical_double_slash_dotdot", kFail, ""};
#ifdef _WIN32
  r.status = kSkip;
  r.detail = "POSIX-only test";
  return r;
#else
  TempDir tmp("canonical");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string sub_dir = JoinPath(tmp.path(), "sub");
  if (!MakeDir(sub_dir) ||
      !WriteTestTextFile(JoinPath(tmp.path(), "data.bin"), "root data") ||
      !WriteTestTextFile(JoinPath(sub_dir, "data.bin"), "sub data"))
  {
    r.detail = "failed to create test files";
    return r;
  }

  ScopedCwd cwd(tmp.path());
  if (!cwd.valid())
  {
    r.detail = "failed to chdir into temp directory";
    return r;
  }

  const std::string dir = CurrentWorkingDir();
  if (dir.empty())
  {
    r.detail = "failed to read current working directory";
    return r;
  }

  const std::string exp_dotdot = dir + "/data.bin";
  const std::string exp_double = dir + "/sub/data.bin";
  const std::string got_dotdot = DiskFile::GetCanonicalPathname("sub//../data.bin");
  const std::string got_double = DiskFile::GetCanonicalPathname("sub//data.bin");

  std::ostringstream errs;
  bool ok = true;
  if (got_dotdot != exp_dotdot)
  {
    ok = false;
    errs << "GetCanonicalPathname(\"sub//../data.bin\")=\"" << got_dotdot
         << "\" (expected \"" << exp_dotdot << "\"); ";
  }
  if (got_double != exp_double)
  {
    ok = false;
    errs << "GetCanonicalPathname(\"sub//data.bin\")=\"" << got_double
         << "\" (expected \"" << exp_double << "\"); ";
  }

  r.status = ok ? kPass : kFail;
  r.detail = errs.str();
  return r;
#endif
}

// 2. Basepath prefix confusion when basepath has no trailing separator.
TestResult test_basepath_prefix_confusion()
{
  TestResult r = {"2_basepath_prefix_confusion", kFail, ""};

  TempDir tmp("prefix");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string base = JoinPath(tmp.path(), "t_foo");
  const std::string foobar = JoinPath(tmp.path(), "t_foobar");
  const std::string file = JoinPath(foobar, "secret.bin");
  const std::string par_base = JoinPath(base, "prefix_set");
  const std::string payload(1024, 'S');

  if (!MakeDir(base) || !MakeDir(foobar) || !WriteTestTextFile(file, payload))
  {
    r.detail = "failed to create test directories and file";
    return r;
  }

  std::string checked_file = file;
  const bool is_under = DiskFile::IsUnderBasePath(base, checked_file);
  const bool has_linked = DiskFile::HasLinkedDirectory(base, file);

  Par2SetCreator creator;
  const Result rc = creator.Process(
    16u * 1024u * 1024u,
    base,
    1,
    1,
    par_base,
    {file},
    512,
    0,
    scUniform,
    1,
    1);

  std::string recorded_names;
  if (rc == eSuccess)
  {
    Par2Verifier verifier(base);
    if (verifier.AddPar2File(par_base + ".par2", true) == eSuccess)
    {
      std::vector<Par2FileInfo> files;
      if (verifier.GetFileInfo(&files))
      {
        for (size_t i = 0; i < files.size(); ++i)
        {
          if (i > 0)
            recorded_names += ",";
          recorded_names += files[i].filename;
        }
      }
    }
  }

  std::ostringstream errs;
  bool ok = true;
  if (is_under)
  {
    ok = false;
    errs << "IsUnderBasePath returned true (expected false); ";
  }
  if (!has_linked)
  {
    ok = false;
    errs << "HasLinkedDirectory returned false (expected true); ";
  }
  if (rc == eSuccess)
  {
    ok = false;
    errs << "Par2SetCreator::Process succeeded (rc=0";
    if (!recorded_names.empty())
      errs << ", recorded=\"" << recorded_names << "\"";
    errs << "); ";
  }

  r.status = ok ? kPass : kFail;
  r.detail = errs.str();
  return r;
}

// 3. FilenameMatcher::Find short-circuits ASCII percent-encoded CP1252 bytes.
TestResult test_filenamematcher_cp1252_undefined_bytes()
{
  TestResult r = {"3_filenamematcher_cp1252_undefined_bytes", kFail, ""};
#ifdef _WIN32
  r.status = kSkip;
  r.detail = "POSIX-only test";
  return r;
#else
  TempDir tmp("cp1252");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string target = JoinPath(tmp.path(), "a\x81.bin");
  const std::string query = JoinPath(tmp.path(), "a%81.bin");

  if (!WriteTestTextFile(target, "cp1252 undefined byte test"))
  {
    r.detail = "failed to create target file";
    return r;
  }

  FilenameMatcher matcher;
  const std::string resolved = matcher.Resolve(query);

  if (resolved != target)
  {
    std::ostringstream oss;
    oss << "Resolve(\"" << EscapeNonAscii(query) << "\")=\"" << EscapeNonAscii(resolved)
        << "\" (expected \"" << EscapeNonAscii(target) << "\")";
    r.detail = oss.str();
    return r;
  }

  r.status = kPass;
  return r;
#endif
}

// 4. Empty -a argument steals the first source file as the archive name.
TestResult test_cli_create_empty_par_arg()
{
  TestResult r = {"4_cli_create_empty_par_arg", kFail, ""};

  TempDir tmp("empty_par");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string f1 = JoinPath(tmp.path(), "file1.bin");
  const std::string f2 = JoinPath(tmp.path(), "file2.bin");
  const std::string payload1(1024, '1');
  const std::string payload2(1024, '2');

  if (!WriteTestTextFile(f1, payload1) || !WriteTestTextFile(f2, payload2))
  {
    r.detail = "failed to write source files";
    return r;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  const char *argv[] = {"par2", "create", "-a", "", f1.c_str(), f2.c_str()};
  const Result rc = run(6, argv, sout, serr);
  const bool stolen_par_created = DiskFile::FileExists(f1 + ".par2");

  if (rc != eInvalidCommandLineArguments || stolen_par_created)
  {
    std::ostringstream oss;
    oss << "expected rc=" << static_cast<int>(eInvalidCommandLineArguments)
        << " (eInvalidCommandLineArguments) and no file1.bin.par2, got rc="
        << static_cast<int>(rc)
        << ", file1.bin.par2_exists=" << (stolen_par_created ? "true" : "false");
    r.detail = oss.str();
    return r;
  }

  r.status = kPass;
  return r;
}

// 5. Passing two separate version flags omits copyright text unlike -VV.
TestResult test_cli_double_version_flag()
{
  TestResult r = {"5_cli_double_version_flag", kFail, ""};

  std::ostringstream errs;
  bool ok = true;

  {
    std::ostringstream sout;
    std::ostringstream serr;
    const char *argv[] = {"par2", "-V", "-V"};
    const Result rc = run(3, argv, sout, serr);
    const std::string out = sout.str();
    if (rc != eSuccess || out.find("Copyright") == std::string::npos)
    {
      ok = false;
      errs << "(-V -V) rc=" << static_cast<int>(rc)
           << ", has_Copyright=" << (out.find("Copyright") != std::string::npos ? "true" : "false")
           << "; ";
    }
  }

  {
    std::ostringstream sout;
    std::ostringstream serr;
    const char *argv[] = {"par2", "--version", "--version"};
    const Result rc = run(3, argv, sout, serr);
    const std::string out = sout.str();
    if (rc != eSuccess || out.find("Copyright") == std::string::npos)
    {
      ok = false;
      errs << "(--version --version) rc=" << static_cast<int>(rc)
           << ", has_Copyright=" << (out.find("Copyright") != std::string::npos ? "true" : "false")
           << "; ";
    }
  }

  r.status = ok ? kPass : kFail;
  r.detail = errs.str();
  return r;
}

// 6. UTF-8 BOM at start of @listfile silently drops the first listed file.
TestResult test_cli_listfile_utf8_bom()
{
  TestResult r = {"6_cli_listfile_utf8_bom", kFail, ""};

  TempDir tmp("bom");
  if (!tmp.valid())
  {
    r.detail = "failed to create temp directory";
    return r;
  }

  const std::string f1 = JoinPath(tmp.path(), "f1.bin");
  const std::string f2 = JoinPath(tmp.path(), "f2.bin");
  const std::string set_par = JoinPath(tmp.path(), "bomset.par2");
  const std::string listfile = JoinPath(tmp.path(), "files.txt");
  const std::string payload1(1024, 'A');
  const std::string payload2(1024, 'B');

  if (!WriteTestTextFile(f1, payload1) || !WriteTestTextFile(f2, payload2))
  {
    r.detail = "failed to write source files";
    return r;
  }

  const std::string list_content = std::string("\xEF\xBB\xBF") + f1 + "\n" + f2 + "\n";
  if (!WriteTestTextFile(listfile, list_content))
  {
    r.detail = "failed to write listfile";
    return r;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  const std::string at_list = "@" + listfile;
  const char *argv[] = {"par2", "create", set_par.c_str(), at_list.c_str()};
  const Result rc = run(4, argv, sout, serr);
  if (rc != eSuccess)
  {
    std::ostringstream oss;
    oss << "par2 create failed with rc=" << static_cast<int>(rc);
    r.detail = oss.str();
    return r;
  }

  Par2Verifier verifier(tmp.path());
  const Result add_rc = verifier.AddPar2File(set_par, true);
  std::vector<Par2FileInfo> files;
  const bool got_info = (add_rc == eSuccess) && verifier.GetFileInfo(&files);

  bool has_f1 = false;
  std::string names;
  for (size_t i = 0; i < files.size(); ++i)
  {
    if (i > 0)
      names += ",";
    names += files[i].filename;
    if (files[i].filename == "f1.bin")
      has_f1 = true;
  }

  if (!got_info || files.size() != 2 || !has_f1)
  {
    std::ostringstream oss;
    oss << "expected 2 files including f1.bin, got add_rc=" << static_cast<int>(add_rc)
        << ", count=" << files.size() << ", files=[" << names << "]";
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
    test_posix_canonical_double_slash_dotdot(),
    test_basepath_prefix_confusion(),
    test_filenamematcher_cp1252_undefined_bytes(),
    test_cli_create_empty_par_arg(),
    test_cli_double_version_flag(),
    test_cli_listfile_utf8_bom(),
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
