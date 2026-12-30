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
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <list>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#ifdef _WIN32
#include <windows.h>
#else
#include <csignal>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include "libpar2internal.h"

using namespace par2;

namespace
{

#ifdef _WIN32
std::atomic<bool> g_hung_worker(false);
#endif

struct TestResult
{
  const char *name;
  bool passed;
  bool skipped;
  std::string detail;
};

static std::string JoinPath(const std::string &dir, const std::string &name)
{
  if (dir.empty())
    return name;
  const char last = dir.back();
  if (last == '/' || last == '\\')
    return dir + name;
  return dir + PATHSEP + name;
}

static void RemovePathBestEffort(const std::string &path)
{
  std::remove(path.c_str());
}

static void RemoveDirContents(const std::string &dir)
{
  if (dir.empty())
    return;

  std::unique_ptr<std::list<std::string>> files = DiskFile::FindFiles(dir, "*", false);
  if (files)
  {
    for (const std::string &f : *files)
      RemovePathBestEffort(f);
  }
}

class TempDir
{
public:
  TempDir() : owns_(false) {}

  ~TempDir()
  {
    Cleanup();
  }

  bool Create(std::string &error)
  {
#ifdef _WIN32
    char tempbase[MAX_PATH];
    DWORD len = ::GetTempPathA(MAX_PATH, tempbase);
    if (len == 0 || len >= MAX_PATH)
    {
      error = "GetTempPathA failed";
      return false;
    }

    static std::atomic<unsigned int> counter(0);
    for (int attempt = 0; attempt < 32; ++attempt)
    {
      std::ostringstream oss;
      oss << tempbase << "creator_rs_bugs_" << ::GetCurrentProcessId() << "_" << counter++;
      std::string candidate = oss.str();
      if (::CreateDirectoryA(candidate.c_str(), NULL))
      {
        path_ = candidate;
        owns_ = true;
        return true;
      }
    }
    error = "CreateDirectoryA failed";
    return false;
#else
    const char *envtmp = std::getenv("TMPDIR");
    std::string base = (envtmp && envtmp[0] != '\0') ? envtmp : "/tmp";
    if (!base.empty() && base.back() == '/')
      base.pop_back();
    std::string tmpl = base + "/creator_rs_bugs_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    char *created = ::mkdtemp(buf.data());
    if (!created)
    {
      error = "mkdtemp failed";
      return false;
    }
    path_ = created;
    owns_ = true;
    return true;
#endif
  }

  const std::string &Path() const { return path_; }

  std::string BasePathWithSep() const
  {
    if (path_.empty())
      return "";
    const char last = path_.back();
    if (last == '/' || last == '\\')
      return path_;
    return path_ + PATHSEP;
  }

  void Disown() { owns_ = false; }

  void Cleanup()
  {
    if (!owns_ || path_.empty())
      return;

    RemoveDirContents(path_);
#ifdef _WIN32
    ::RemoveDirectoryA(path_.c_str());
#else
    ::rmdir(path_.c_str());
#endif
    owns_ = false;
    path_.clear();
  }

private:
  TempDir(const TempDir &) = delete;
  TempDir &operator=(const TempDir &) = delete;

  std::string path_;
  bool owns_;
};

static bool WriteFileWithDiskFile(const std::string &path, size_t size, u32 seed, std::string &error)
{
  DiskFile file;
  if (!file.Create(path, (u64)size))
  {
    error = "DiskFile::Create failed for " + path;
    return false;
  }

  if (size > 0)
  {
    std::vector<u8> data(size);
    u32 value = seed;
    for (size_t i = 0; i < size; ++i)
    {
      value = value * 1664525u + 1013904223u;
      data[i] = (u8)(value >> 24);
    }

    if (!file.Write(0, data.data(), data.size()))
    {
      file.Close();
      file.Delete();
      error = "DiskFile::Write failed for " + path;
      return false;
    }
  }

  if (!file.Close())
  {
    file.Delete();
    error = "DiskFile::Close failed for " + path;
    return false;
  }

  return true;
}

#ifndef _WIN32
static void WriteAll(int fd, const char *data, size_t len)
{
  size_t off = 0;
  while (off < len)
  {
    ssize_t n = ::write(fd, data + off, len - off);
    if (n <= 0)
      break;
    off += (size_t)n;
  }
}

static std::string ReadAll(int fd)
{
  std::string out;
  char buf[256];
  for (;;)
  {
    ssize_t n = ::read(fd, buf, sizeof(buf));
    if (n <= 0)
      break;
    out.append(buf, (size_t)n);
    if (out.size() > 4096)
      break;
  }
  return out;
}
#endif

static bool RunIsolated(const std::function<bool(std::string &)> &fn,
                        unsigned int timeout_seconds,
                        std::string &detail)
{
#ifndef _WIN32
  std::cout.flush();
  std::cerr.flush();
  std::fflush(stdout);
  std::fflush(stderr);

  int pipefd[2] = {-1, -1};
  if (::pipe(pipefd) != 0)
  {
    detail = "pipe() failed";
    return false;
  }

  pid_t pid = ::fork();
  if (pid < 0)
  {
    ::close(pipefd[0]);
    ::close(pipefd[1]);
    detail = "fork() failed";
    return false;
  }

  if (pid == 0)
  {
    ::close(pipefd[0]);
    if (timeout_seconds > 0)
      ::alarm(timeout_seconds);

    std::string child_detail;
    bool ok = fn(child_detail);

    std::string payload = ok ? "OK" : ("FAIL:" + child_detail);
    WriteAll(pipefd[1], payload.data(), payload.size());
    ::close(pipefd[1]);

    std::fflush(stdout);
    std::fflush(stderr);
    ::_exit(ok ? 0 : 1);
  }

  ::close(pipefd[1]);
  std::string payload = ReadAll(pipefd[0]);
  ::close(pipefd[0]);

  int status = 0;
  pid_t waited = ::waitpid(pid, &status, 0);
  if (waited != pid)
  {
    detail = "waitpid() failed";
    return false;
  }

  if (WIFSIGNALED(status))
  {
    int sig = WTERMSIG(status);
    std::ostringstream oss;
    if (sig == SIGALRM)
      oss << "timed out after " << timeout_seconds << "s (SIGALRM)";
    else
      oss << "terminated by signal " << sig;
    detail = oss.str();
    return false;
  }

  if (WIFEXITED(status))
  {
    int code = WEXITSTATUS(status);
    if (code == 0 && payload == "OK")
      return true;
    if (payload.compare(0, 5, "FAIL:") == 0)
      detail = payload.substr(5);
    else if (payload.empty())
    {
      std::ostringstream oss;
      oss << "child exited with status " << code << " without completing (possible abort/sanitizer)";
      detail = oss.str();
    }
    else
    {
      std::ostringstream oss;
      oss << "child exited with status " << code << ": " << payload;
      detail = oss.str();
    }
    return false;
  }

  detail = "child stopped abnormally";
  return false;
#else
  struct SharedState
  {
    std::mutex mu;
    std::condition_variable cv;
    bool done = false;
    bool ok = false;
    std::string detail;
  };

  std::shared_ptr<SharedState> state(new SharedState);
  std::thread worker([state, fn]() {
    std::string local_detail;
    bool ok = fn(local_detail);
    {
      std::lock_guard<std::mutex> lock(state->mu);
      state->ok = ok;
      state->detail = local_detail;
      state->done = true;
    }
    state->cv.notify_all();
  });

  if (timeout_seconds == 0)
  {
    worker.join();
    detail = state->detail;
    return state->ok;
  }

  bool finished = false;
  {
    std::unique_lock<std::mutex> lock(state->mu);
    finished = state->cv.wait_for(
      lock,
      std::chrono::seconds(timeout_seconds),
      [state]() { return state->done; });
    if (finished)
      detail = state->detail;
  }

  if (!finished)
  {
    g_hung_worker.store(true);
    worker.detach();
    std::ostringstream oss;
    oss << "timed out after " << timeout_seconds << "s";
    detail = oss.str();
    return false;
  }

  worker.join();
  return state->ok;
#endif
}

// Test 1: ReedSolomon<Galois16>::Compute drops the wrong row on zero-pivot failure.
static TestResult Test1_RSZeroPivotRowDrop()
{
  TestResult r = {"1_rs16_zero_pivot_row_drop", false, false, ""};

  ReedSolomon<Galois16> rs;
  std::vector<bool> present(10, true);
  present[0] = false;
  present[8] = false;
  present[9] = false;

  if (!rs.SetInput(present))
  {
    r.detail = "SetInput failed";
    return r;
  }

  const u16 exponents[] = {0, 13107, 21845, 21846};
  for (u16 exp : exponents)
  {
    if (!rs.SetOutput(true, exp))
    {
      r.detail = "SetOutput failed";
      return r;
    }
  }

  if (!rs.Compute(0))
  {
    r.detail = "Compute(0) returned false for 10 inputs missing {0,8,9} with exponents {0,13107,21845,21846}";
    return r;
  }

  r.passed = true;
  return r;
}

// Test 2: Galois::pow, operator^, operator^= for exponent > Limit.
static TestResult Test2_GaloisPowLargeExponent()
{
  TestResult r = {"2_galois_pow_large_exponent", false, false, ""};
  std::ostringstream errs;
  bool ok = true;

  {
    const unsigned int exp = 2000u;
    const Galois8 base(Galois8(254).ALog());
    const Galois8 expected(Galois8((u8)((254u * exp) % 255u)).ALog());

    const Galois8 p = base.pow(exp);
    const Galois8 c = base ^ exp;
    Galois8 ce = base;
    ce ^= exp;

    if (p.Value() != expected.Value())
    {
      ok = false;
      errs << "Galois8.pow(2000)=" << (unsigned int)p.Value()
           << " expected=" << (unsigned int)expected.Value() << "; ";
    }
    if (c.Value() != expected.Value())
    {
      ok = false;
      errs << "Galois8^(2000)=" << (unsigned int)c.Value()
           << " expected=" << (unsigned int)expected.Value() << "; ";
    }
    if (ce.Value() != expected.Value())
    {
      ok = false;
      errs << "Galois8^=(2000)=" << (unsigned int)ce.Value()
           << " expected=" << (unsigned int)expected.Value() << "; ";
    }
  }

  {
    const unsigned int exp = 70000u;
    const Galois16 base(Galois16(65534).ALog());
    const Galois16 expected(Galois16((u16)(((u64)65534u * (u64)exp) % 65535u)).ALog());

    const Galois16 p = base.pow(exp);
    const Galois16 c = base ^ exp;
    Galois16 ce = base;
    ce ^= exp;

    if (p.Value() != expected.Value())
    {
      ok = false;
      errs << "Galois16.pow(70000)=" << (unsigned int)p.Value()
           << " expected=" << (unsigned int)expected.Value() << "; ";
    }
    if (c.Value() != expected.Value())
    {
      ok = false;
      errs << "Galois16^(70000)=" << (unsigned int)c.Value()
           << " expected=" << (unsigned int)expected.Value() << "; ";
    }
    if (ce.Value() != expected.Value())
    {
      ok = false;
      errs << "Galois16^=(70000)=" << (unsigned int)ce.Value()
           << " expected=" << (unsigned int)expected.Value() << "; ";
    }
  }

  r.passed = ok;
  r.detail = errs.str();
  return r;
}

// Test 3: ReedSolomon<Galois8>::SetInput wraps base to 0 for > 255 inputs, and
// ReedSolomon<Galois16>::SetInput(32769) leaves partial state on failure.
static TestResult Test3_RSSetInputBoundsAndPartialState()
{
  TestResult r = {"3_rs_setinput_bounds_and_partial_state", false, false, ""};
  std::ostringstream errs;
  bool ok = true;

  {
    ReedSolomon<Galois8> rs8_count;
    if (rs8_count.SetInput(257))
    {
      ok = false;
      errs << "RS<Galois8>::SetInput(257) returned true; ";
    }
  }

  {
    ReedSolomon<Galois8> rs8_vec;
    std::vector<bool> present(257, true);
    if (rs8_vec.SetInput(present))
    {
      ok = false;
      errs << "RS<Galois8>::SetInput(vec[257]) returned true; ";
    }
  }

  {
    ReedSolomon<Galois16> rs16_count;
    bool set_ok = rs16_count.SetInput(32769);
    if (set_ok)
    {
      ok = false;
      errs << "RS<Galois16>::SetInput(32769) returned true; ";
    }
    else
    {
      bool out_ok = rs16_count.SetOutput(false, 1);
      bool comp_ok = out_ok && rs16_count.Compute(0);
      if (comp_ok)
      {
        ok = false;
        errs << "RS<Galois16> succeeded in SetOutput(false,1)+Compute(0) after failed SetInput(32769); ";
      }
    }
  }

  {
    ReedSolomon<Galois16> rs16_vec;
    std::vector<bool> present(32769, true);
    bool set_ok = rs16_vec.SetInput(present);
    if (set_ok)
    {
      ok = false;
      errs << "RS<Galois16>::SetInput(vec[32769]) returned true; ";
    }
    else
    {
      bool out_ok = rs16_vec.SetOutput(false, 1);
      bool comp_ok = out_ok && rs16_vec.Compute(0);
      if (comp_ok)
      {
        ok = false;
        errs << "RS<Galois16> succeeded in SetOutput(false,1)+Compute(0) after failed SetInput(vec[32769]); ";
      }
    }
  }

  r.passed = ok;
  r.detail = errs.str();
  return r;
}

// Test 4: AllocateRecoveryBlocks with scVariable and recoveryfilecount = 32 hangs.
static TestResult Test4_AllocateRecoveryBlocksVariable32()
{
  TestResult r = {"4_allocate_recovery_blocks_scvariable_32", false, false, ""};

  std::string detail;
  bool ok = RunIsolated([](std::string &out_detail) -> bool {
    std::string err;
    u64 size = 0;
    bool res = ComputeRecoveryFilesSize(&err, &size, scVariable, 32, 32, 4096, 4096, 100);
    if (res)
    {
      out_detail = "ComputeRecoveryFilesSize returned true instead of false";
      return false;
    }
    return true;
  }, 2, detail);

  r.passed = ok;
  r.detail = detail;
  return r;
}

// Test 5: Par2SetCreator::CalculateProcessBlockSize sets chunksize = 0 when memorylimit = 0.
static TestResult Test5_CalculateProcessBlockSizeZeroChunk()
{
  TestResult r = {"5_process_zero_memorylimit_hang", false, false, ""};

  TempDir tmp;
  std::string err;
  if (!tmp.Create(err))
  {
    r.detail = err;
    return r;
  }

  const std::string src = JoinPath(tmp.Path(), "input.bin");
  if (!WriteFileWithDiskFile(src, 4096, 0x12345678u, err))
  {
    r.detail = err;
    return r;
  }

  const std::string basepath = tmp.BasePathWithSep();
  const std::string parname = JoinPath(tmp.Path(), "out");

  std::string detail;
  bool ok = RunIsolated([&tmp, &basepath, &parname, &src](std::string &out_detail) -> bool {
    tmp.Disown();
    Par2SetCreator creator;
    Result res = creator.Process(0, basepath, 1, 1, parname, {src}, 4096, 0, scUniform, 1, 4);
    if (res == eSuccess)
    {
      out_detail = "Process returned eSuccess with memorylimit=0 and recoveryblockcount=4";
      return false;
    }
    return true;
  }, 2, detail);

  tmp.Cleanup();
  r.passed = ok;
  r.detail = detail;
  return r;
}

static bool WriteFirstByteFileWithDiskFile(const std::string &path, size_t size, u8 first_byte, std::string &error)
{
  DiskFile file;
  if (!file.Create(path, (u64)size))
  {
    error = "DiskFile::Create failed for " + path;
    return false;
  }

  if (size > 0)
  {
    std::vector<u8> data(size, 0);
    data[0] = first_byte;
    if (!file.Write(0, data.data(), data.size()))
    {
      file.Close();
      file.Delete();
      error = "DiskFile::Write failed for " + path;
      return false;
    }
  }

  if (!file.Close())
  {
    file.Delete();
    error = "DiskFile::Close failed for " + path;
    return false;
  }

  return true;
}

// Test 6: Zero-byte source files trigger assert/heap-buffer-overflow.
static TestResult Test6_ZeroByteSourceFiles()
{
  TestResult r = {"6_zero_byte_source_files", false, false, ""};

  TempDir tmp;
  std::string err;
  if (!tmp.Create(err))
  {
    r.detail = err;
    return r;
  }

  const std::string empty_file = JoinPath(tmp.Path(), "aaa_empty");
  const std::string nonempty_a = JoinPath(tmp.Path(), "zzz_nonempty");
  const std::string nonempty_b = JoinPath(tmp.Path(), "non2");

  // First bytes 30 and 130 (zero-padded to 4096) place aaa_empty first in
  // FileId sort order so deferhashcomputation in ProcessData visits the
  // zero-block file before a non-empty block.
  if (!WriteFileWithDiskFile(empty_file, 0, 1u, err) ||
      !WriteFirstByteFileWithDiskFile(nonempty_a, 4096, 30u, err) ||
      !WriteFirstByteFileWithDiskFile(nonempty_b, 4096, 130u, err))
  {
    r.detail = err;
    return r;
  }

  std::string detail_open;
  bool open_ok = RunIsolated([&tmp, &empty_file](std::string &out_detail) -> bool {
    tmp.Disown();
    ProgressMeter<u64> progress(0, phHashing, 0);
    Par2CreatorSourceFile sf;
    bool ok = sf.Open(empty_file, 4096, false, false, "", progress, Backends());
    if (!ok)
    {
      out_detail = "Par2CreatorSourceFile::Open returned false for 0-byte file";
      return false;
    }
    if (sf.BlockCount() != 0)
    {
      std::ostringstream oss;
      oss << "expected BlockCount()==0, got " << sf.BlockCount();
      out_detail = oss.str();
      return false;
    }
    sf.Close();
    return true;
  }, 2, detail_open);

  const std::string basepath = tmp.BasePathWithSep();
  const std::string parname = JoinPath(tmp.Path(), "zeroset");
  std::string detail_process;
  bool process_ok = RunIsolated([&tmp, &basepath, &parname, &empty_file, &nonempty_a, &nonempty_b](std::string &out_detail) -> bool {
    tmp.Disown();
    Par2SetCreator creator;
    Result res = creator.Process(
      1048576,
      basepath,
      1,
      1,
      parname,
      {empty_file, nonempty_a, nonempty_b},
      4096,
      0,
      scUniform,
      1,
      2);
    if (res != eSuccess)
    {
      std::ostringstream oss;
      oss << "Par2SetCreator::Process returned " << (int)res;
      out_detail = oss.str();
      return false;
    }
    return true;
  }, 2, detail_process);

  tmp.Cleanup();

  std::ostringstream errs;
  if (!open_ok)
    errs << "Open(empty): " << detail_open << "; ";
  if (!process_ok)
    errs << "Process({aaa_empty,zzz_nonempty,non2}): " << detail_process << "; ";

  r.passed = open_ok && process_ok;
  r.detail = errs.str();
  return r;
}

// Test 7: VerificationPacket::Create(214748365u) 32-bit size_t overflow.
static TestResult Test7_VerificationPacketSizeOverflow()
{
  TestResult r = {"7_verification_packet_32bit_overflow", false, false, ""};
#if SIZE_MAX <= 0xffffffffu
  VerificationPacket vp;
  if (vp.Create(214748365u))
  {
    r.detail = "VerificationPacket::Create(214748365u) returned true on 32-bit host";
    return r;
  }
  r.passed = true;
  return r;
#else
  r.passed = true;
  r.skipped = true;
  r.detail = "SKIP (64-bit host)";
  return r;
#endif
}

} // namespace

int main()
{
  const std::vector<TestResult> results = {
    Test1_RSZeroPivotRowDrop(),
    Test2_GaloisPowLargeExponent(),
    Test3_RSSetInputBoundsAndPartialState(),
    Test4_AllocateRecoveryBlocksVariable32(),
    Test5_CalculateProcessBlockSizeZeroChunk(),
    Test6_ZeroByteSourceFiles(),
    Test7_VerificationPacketSizeOverflow(),
  };

  bool any_failed = false;
  for (const TestResult &r : results)
  {
    if (r.skipped)
    {
      std::cout << "SKIP " << r.name << ": " << r.detail << std::endl;
    }
    else if (r.passed)
    {
      std::cout << "PASS " << r.name << std::endl;
    }
    else
    {
      any_failed = true;
      std::cout << "FAIL " << r.name;
      if (!r.detail.empty())
        std::cout << ": " << r.detail;
      std::cout << std::endl;
    }
  }

  const int rc = any_failed ? 1 : 0;
#ifdef _WIN32
  if (g_hung_worker.load())
  {
    std::cout.flush();
    std::cerr.flush();
    std::_Exit(rc);
  }
#endif
  return rc;
}
