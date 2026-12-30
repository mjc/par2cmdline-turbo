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


#include <iostream>
#include <fstream>
#include <functional>
#include <iterator>
#include <sstream>
#include <string>
#include <vector>

#ifdef _WIN32
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <mutex>
#include <thread>
#include <windows.h>
#else
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include "libpar2internal.h"

using namespace par2;


static const size_t smallestlimit = 1048576;

static void WriteTestFile(const std::string &name, size_t size) {
  std::string data(size, 0);
  u32 value = (u32)size;
  for (char &byte : data) {
    value = value * 1664525u + 1013904223u;
    byte = (char)(value >> 24);
  }

  std::ofstream file(name, std::ofstream::out | std::ofstream::binary);
  file.write(data.data(), (std::streamsize)data.size());
}

// Read and delete the files of a set with one recovery file, which are empty
// where they were not created
static std::vector<std::string> TakeSet(const std::string &name, u32 recoveryblocks) {
  std::vector<std::string> contents;
  for (const std::string &filename : {name + ".par2", name + ".vol0+" + std::to_string(recoveryblocks) + ".par2"}) {
    {
      std::ifstream file(filename, std::ifstream::in | std::ifstream::binary);
      contents.push_back(std::string(std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()));
    }
    remove(filename.c_str());
  }
  return contents;
}

// Records the steps of the work in the order they first report
class PhaseRecorder : public Par2Observer
{
public:
  void OnProgress(Phase phase, u32) override
  {
    std::lock_guard<std::mutex> lock(mutex);
    if (std::find(phases.begin(), phases.end(), phase) == phases.end())
      phases.push_back(phase);
  }

  std::vector<Phase> phases;

private:
  std::mutex mutex;
};

// Works its coefficients out from the exponents in the chunks it takes the
// offer in, and uses the factors it is given in the others
class OfferedProcessor : public Processor
{
public:
  OfferedProcessor(u32 numthreads, std::vector<bool> _takes, std::atomic<u32> *_mistakes)
    : rs(), inner(rs, numthreads), takes(_takes), mistakes(_mistakes) {}

  bool Init(size_t maxlength, u32 outputcount) override {return inner.Init(maxlength, outputcount);}
  void SetChunkLength(size_t length) override {inner.SetChunkLength(length);}
  void ResetOutput(void) override {inner.ResetOutput();}

  bool OfferRecoveryExponents(u32 inputcount, const u16 *exponents, u32 exponentcount) override
  {
    taken = takes[std::min(chunk++, takes.size() - 1)];

    if (taken && columns.empty()) {
      ReedSolomon<Galois16> solver;
      solver.SetInput(inputcount);
      for (u32 output = 0; output < exponentcount; ++output)
        solver.SetOutput(false, exponents[output]);
      solver.Compute(0, vbNone);

      columns.resize(inputcount);
      for (u32 input = 0; input < inputcount; ++input) {
        for (u32 output = 0; output < exponentcount; ++output)
          columns[input].push_back(solver.GetFactor(input, output));
      }
    }

    return taken;
  }

  void WaitForAdd(void) override {inner.WaitForAdd();}
  std::future<void> AddInput(const void *data, size_t length, u32 inputindex, const u16 *factors) override
  {
    if (taken != (factors == 0))
      ++*mistakes;
    return inner.AddInput(data, length, inputindex, taken ? columns[inputindex].data() : factors);
  }
  void EndInput(void) override {inner.EndInput();}
  bool GetOutput(u32 index, void *out) override {return inner.GetOutput(index, out);}

private:
  ReedSolomon<Galois16> rs;
  std::vector<std::vector<u16> > columns;
  ReferenceProcessor inner;
  std::vector<bool> takes;
  std::atomic<u32> *mistakes;
  size_t chunk = 0;
  bool taken = false;
};

// The matrix is built only for a processor which declines the exponents, and
// the set is the same whichever of them works the coefficients out
int test1() {
  const std::string datafile = "par2creator_test1.data";
  const u64 blocksize = 262144;
  const u32 recoveryblocks = 6;
  WriteTestFile(datafile, 5 * blocksize + 777);

  struct Case {
    const char        *name;
    std::vector<bool>  takes;   // By chunk, or empty for the built in processor
    std::vector<Phase> phases;
  };
  const std::vector<Case> cases = {
    {"the built in processor", {}, {phHashing, phConstructing, phProcessing}},
    {"a processor which declines", {false}, {phHashing, phConstructing, phProcessing}},
    {"a processor which takes the offer", {true}, {phHashing, phProcessing}},
    {"a processor which declines after the first chunk", {true, false}, {phHashing, phProcessing, phConstructing}},
  };

  int failed = 0;
  std::vector<std::string> expected;

  for (const Case &testcase : cases) {
    std::atomic<u32> mistakes(0);
    Backends backends;
    if (!testcase.takes.empty()) {
      backends.processor = [&](const ProcessorConfig &config) {
        return std::unique_ptr<Processor>(new OfferedProcessor(config.numthreads, testcase.takes, &mistakes));
      };
    }

    PhaseRecorder recorder;
    Par2Creator creator("", backends);
    creator.SetObserver(&recorder);
    creator.SetSourceFiles({datafile});
    creator.SetBlockSize(blocksize);
    creator.SetRecoveryBlockCount(recoveryblocks);
    creator.SetRecoveryFileScheme(scUniform, 1);
    creator.SetMemoryLimit(smallestlimit);

    const Result result = creator.Create("par2creator_test1");
    const std::vector<std::string> set = TakeSet("par2creator_test1", recoveryblocks);
    if (expected.empty())
      expected = set;

    recorder.phases.erase(std::remove(recorder.phases.begin(), recorder.phases.end(), phWriting), recorder.phases.end());

    if (result != eSuccess) {
      std::cerr << "creating with " << testcase.name << " returned " << result << std::endl;
      failed = 1;
    } else if (set != expected || set[1].size() < recoveryblocks * blocksize) {
      std::cerr << "creating with " << testcase.name << " wrote a different set" << std::endl;
      failed = 1;
    } else if (mistakes != 0) {
      std::cerr << testcase.name << " was given factors it had no use for, or none where it needed them" << std::endl;
      failed = 1;
    } else if (recorder.phases != testcase.phases) {
      std::cerr << "creating with " << testcase.name << " reported the phases";
      for (Phase phase : recorder.phases)
        std::cerr << " " << phase;
      std::cerr << std::endl;
      failed = 1;
    }
  }

  remove(datafile.c_str());

  return failed;
}

// Counts the blocks submitted to it, and once cancelling is set asks the
// create to stop at the first of them
class CountingHasher : public ReferenceHasher
{
public:
  CountingHasher(std::atomic<u32> *_submitted, Par2Creator *_cancelling)
    : submitted(_submitted), cancelling(_cancelling) {}

  void SubmitBlocks(const void *data, u32 count, size_t filelength) override
  {
    *submitted += count;
    if (cancelling)
      cancelling->Cancel();
    ReferenceHasher::SubmitBlocks(data, count, filelength);
  }

private:
  std::atomic<u32> *submitted;
  Par2Creator *cancelling;
};

// The blocks of a create are hashed by the hasher it is given whenever a block
// of each file hashed at once fits the memory limit, and the set is the same
// when they are not
int test2() {
  struct Case {
    const char *name;
    u64         blocksize;
    u32         recoveryblocks;
    size_t      memorylimit;
    u32         filethreads;
    bool        given;
  };
  const Case cases[] = {
    {"recovery data which fits the memory limit", 524288, 3, 16 * smallestlimit, 2, true},
    {"recovery data which does not fit", 524288, 3, smallestlimit, 2, true},
    {"no recovery data", 524288, 0, smallestlimit, 2, true},
    {"a block for one file at once", 1048576, 3, smallestlimit, 1, true},
    {"no room for a block of each of two files", 1048576, 3, smallestlimit, 2, false},
    {"no room for a block", 1048580, 3, smallestlimit, 1, false},
  };

  int failed = 0;

  for (const Case &testcase : cases) {
    const u64 blocksize = testcase.blocksize;
    const std::vector<size_t> sizes = {1, 16383, 16384, 16385, (size_t)blocksize, (size_t)(2 * blocksize + 777)};

    std::vector<std::string> files;
    u32 blocks = 0;
    for (size_t size : sizes) {
      files.push_back("par2creator_test2." + std::to_string(files.size()) + ".data");
      WriteTestFile(files.back(), size);
      blocks += (u32)((size + blocksize - 1) / blocksize);
    }

    std::vector<std::string> sets[2];
    std::atomic<u32> hashers(0);
    std::atomic<u32> submitted(0);

    for (int counted = 0; counted < 2; ++counted) {
      Backends backends;
      if (counted) {
        backends.hasher = [&](const HasherConfig &) {
          ++hashers;
          return std::unique_ptr<Hasher>(new CountingHasher(&submitted, 0));
        };
      }

      Par2Creator creator("", backends);
      creator.SetSourceFiles(files);
      creator.SetBlockSize(blocksize);
      creator.SetRecoveryBlockCount(testcase.recoveryblocks);
      if (testcase.recoveryblocks > 0)
        creator.SetRecoveryFileScheme(scUniform, 1);
      creator.SetMemoryLimit(counted ? testcase.memorylimit : 64 * smallestlimit);
      creator.SetThreadCounts(2, testcase.filethreads);

      const Result result = creator.Create("par2creator_test2");
      sets[counted] = TakeSet("par2creator_test2", testcase.recoveryblocks);
      if (result != eSuccess) {
        std::cerr << "creating with " << testcase.name << " returned " << result << std::endl;
        failed = 1;
      }
    }

    if (sets[0] != sets[1] || sets[1][0].empty()) {
      std::cerr << "creating with " << testcase.name << " wrote a different set" << std::endl;
      failed = 1;
    }

    if (hashers != (testcase.given ? files.size() : 0) || submitted != (testcase.given ? blocks : 0)) {
      std::cerr << "creating with " << testcase.name << " built " << hashers << " hashers for "
                << files.size() << " files, and gave them " << submitted << " of " << blocks << " blocks" << std::endl;
      failed = 1;
    }

    for (const std::string &file : files)
      remove(file.c_str());
  }

  return failed;
}

// A cancel stops the hashing between two blocks of a file, and a hasher which
// does not take the file on fails the create, with nothing left of the set
int test3() {
  const std::string datafile = "par2creator_test3.data";
  const u64 blocksize = 524288;
  WriteTestFile(datafile, 4 * blocksize);

  class RefusingHasher : public ReferenceHasher
  {
  public:
    bool Init(u64, size_t, bool) override {return false;}
  };

  int failed = 0;

  for (bool cancels : {true, false}) {
    std::atomic<u32> submitted(0);
    Par2Creator *cancelling = 0;
    Backends backends;
    backends.hasher = [&](const HasherConfig &) {
      return cancels ? std::unique_ptr<Hasher>(new CountingHasher(&submitted, cancelling))
                     : std::unique_ptr<Hasher>(new RefusingHasher);
    };

    Par2Creator creator("", backends);
    cancelling = &creator;
    creator.SetSourceFiles({datafile});
    creator.SetBlockSize(blocksize);
    creator.SetRecoveryBlockCount(3);
    creator.SetRecoveryFileScheme(scUniform, 1);
    creator.SetMemoryLimit(smallestlimit);

    const Result result = creator.Create("par2creator_test3");
    const std::vector<std::string> set = TakeSet("par2creator_test3", 3);

    if (result != (cancels ? eCancelled : eFileIOError) || submitted != (cancels ? 1 : 0)) {
      std::cerr << "creating with a hasher which " << (cancels ? "cancels" : "refuses the file")
                << " returned " << result << " after " << submitted << " blocks" << std::endl;
      failed = 1;
    } else if (!set[0].empty() || !set[1].empty()) {
      std::cerr << "a create which stopped while hashing left some of the set" << std::endl;
      failed = 1;
    }
  }

  remove(datafile.c_str());

  return failed;
}

// Run a callback in an isolated child process with a timeout on POSIX, or a
// detached thread on Windows, so hangs, asserts, and signals fail fast.
static bool RunIsolated(const std::function<bool(std::string &)> &fn,
                        unsigned int timeout_seconds,
                        std::string &detail)
{
#ifndef _WIN32
  std::cout.flush();
  std::cerr.flush();

  int pipefd[2] = {-1, -1};
  if (::pipe(pipefd) != 0)
  {
    detail = "pipe() failed";
    return false;
  }

  const pid_t pid = ::fork();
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
    const bool ok = fn(child_detail);
    const std::string payload = ok ? "OK" : ("FAIL:" + child_detail);
    size_t off = 0;
    while (off < payload.size())
    {
      const ssize_t n = ::write(pipefd[1], payload.data() + off, payload.size() - off);
      if (n <= 0)
        break;
      off += (size_t)n;
    }
    ::close(pipefd[1]);
    ::_exit(ok ? 0 : 1);
  }

  ::close(pipefd[1]);
  std::string payload;
  char buf[256];
  for (;;)
  {
    const ssize_t n = ::read(pipefd[0], buf, sizeof(buf));
    if (n <= 0)
      break;
    payload.append(buf, (size_t)n);
    if (payload.size() > 4096)
      break;
  }
  ::close(pipefd[0]);

  int status = 0;
  if (::waitpid(pid, &status, 0) != pid)
  {
    detail = "waitpid() failed";
    return false;
  }

  if (WIFSIGNALED(status))
  {
    const int sig = WTERMSIG(status);
    std::ostringstream oss;
    if (sig == SIGALRM)
      oss << "timed out after " << timeout_seconds << "s (SIGALRM)";
    else if (sig == SIGFPE)
      oss << "terminated by signal " << sig << " (SIGFPE)";
    else
      oss << "terminated by signal " << sig;
    detail = oss.str();
    return false;
  }

  if (WIFEXITED(status))
  {
    const int code = WEXITSTATUS(status);
    if (code == 0 && payload == "OK")
      return true;
    if (payload.compare(0, 5, "FAIL:") == 0)
      detail = payload.substr(5);
    else
      detail = "child exited with status " + std::to_string(code);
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
    const bool ok = fn(local_detail);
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
    worker.detach();
    detail = "timed out after " + std::to_string(timeout_seconds) + "s";
    return false;
  }

  worker.join();
  return state->ok;
#endif
}

// Temporary directory that removes its files when destroyed.
class TempDir
{
public:
  TempDir() : owns_(false) {}
  ~TempDir() { Cleanup(); }

  bool Create(std::string &error)
  {
#ifdef _WIN32
    char tempbase[MAX_PATH];
    const DWORD len = ::GetTempPathA(MAX_PATH, tempbase);
    if (len == 0 || len >= MAX_PATH)
    {
      error = "GetTempPathA failed";
      return false;
    }
    static std::atomic<unsigned int> counter(0);
    for (int attempt = 0; attempt < 32; ++attempt)
    {
      std::ostringstream oss;
      oss << tempbase << "par2creator_test_" << ::GetCurrentProcessId() << "_" << counter++;
      const std::string candidate = oss.str();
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
    std::string tmpl = base + "/par2creator_test_XXXXXX";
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

  std::string Join(const std::string &name) const
  {
    if (path_.empty())
      return name;
    const char last = path_.back();
    if (last == '/' || last == '\\')
      return path_ + name;
    return path_ + PATHSEP + name;
  }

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
    std::unique_ptr<std::list<std::string> > files = DiskFile::FindFiles(path_, "*", false);
    if (files)
    {
      for (const std::string &f : *files)
        std::remove(f.c_str());
    }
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

// AllocateRecoveryBlocks with scVariable and recoveryfilecount >= 32 must be
// rejected instead of shifting by 32 and hanging.
int testScVariable32() {
  std::string detail;
  const bool ok = RunIsolated([](std::string &out_detail) -> bool {
    std::string err;
    u64 size = 0;
    if (ComputeRecoveryFilesSize(&err, &size, scVariable, 32, 32, 4096, 4096, 100))
    {
      out_detail = "ComputeRecoveryFilesSize returned true instead of false";
      return false;
    }
    return true;
  }, 2, detail);

  if (!ok)
  {
    std::cerr << "testScVariable32: " << detail << std::endl;
    return 1;
  }
  return 0;
}

// Par2Creator with scVariable, recoveryblockcount=5 and recoveryfilecount=5
// must not fail with eFileIOError from duplicate set.vol5+0.par2 filenames.
int testScVariableDuplicateVol() {
  TempDir dir;
  std::string err;
  if (!dir.Create(err))
  {
    std::cerr << "testScVariableDuplicateVol: " << err << std::endl;
    return 1;
  }

  const std::string src_path = dir.Join("data.bin");
  WriteTestFile(src_path, 2048);
  const std::string par_path = dir.Join("set.par2");

  Par2Creator creator(dir.Path());
  creator.SetSourceFiles({src_path});
  creator.SetBlockSize(512);
  creator.SetRecoveryBlockCount(5);
  creator.SetRecoveryFileScheme(scVariable, 5);
  creator.SetThreadCounts(1, 1);

  const Result res = creator.Create(par_path);
  if (res == eInvalidCommandLineArguments)
    return 0;

  if (res == eSuccess)
  {
    Par2Verifier verifier(dir.Path());
    verifier.SetThreadCounts(1, 1);
    const Result add_res = verifier.AddPar2File(par_path, true);
    Par2SetInfo info;
    if (add_res == eSuccess && verifier.GetSetInfo(&info) && info.recoveryblockcount == 5)
      return 0;
    std::cerr << "testScVariableDuplicateVol: invalid set after create, add=" << add_res
              << " recoveryblockcount=" << info.recoveryblockcount << std::endl;
    return 1;
  }

  Par2Error last;
  std::cerr << "testScVariableDuplicateVol: unexpected result " << res;
  if (creator.GetLastError(&last))
    std::cerr << " (" << last.message << ")";
  std::cerr << std::endl;
  return 1;
}

// Par2SetCreator::CalculateProcessBlockSize must reject memory limits too small
// for a 4-byte chunk instead of setting chunksize = 0 and hanging forever.
int testZeroChunkSizeHang() {
  TempDir dir;
  std::string err;
  if (!dir.Create(err))
  {
    std::cerr << "testZeroChunkSizeHang: " << err << std::endl;
    return 1;
  }

  const std::string src = dir.Join("input.bin");
  WriteTestFile(src, 4096);
  const std::string basepath = dir.BasePathWithSep();
  const std::string parname = dir.Join("out");

  std::string detail;
  const bool ok = RunIsolated([&dir, &basepath, &parname, &src](std::string &out_detail) -> bool {
    dir.Disown();
    Par2SetCreator creator;
    const Result res = creator.Process(0, basepath, 1, 1, parname, {src}, 4096, 0, scUniform, 1, 4);
    if (res == eSuccess)
    {
      out_detail = "Process returned eSuccess with memorylimit=0 and recoveryblockcount=4";
      return false;
    }
    return true;
  }, 2, detail);

  if (!ok)
  {
    std::cerr << "testZeroChunkSizeHang: " << detail << std::endl;
    return 1;
  }
  return 0;
}

// Huge blocksize (~(u64)3) on a 5-byte file must not wrap u64 ceiling
// division to 0 and trigger SIGFPE in ComputeRecoveryFileCount(scLimited).
int testBlockSizeOverflowSigfpe() {
  TempDir dir;
  std::string err;
  if (!dir.Create(err))
  {
    std::cerr << "testBlockSizeOverflowSigfpe: " << err << std::endl;
    return 1;
  }

  const std::string src_path = dir.Join("five.bin");
  WriteTestFile(src_path, 5);
  const std::string out_path = dir.Join("overflow.par2");

  std::string detail;
  const bool ok = RunIsolated([&dir, &src_path, &out_path](std::string &out_detail) -> bool {
    dir.Disown();
    Par2Creator creator(dir.Path());
    creator.SetSourceFiles({src_path});
    creator.SetBlockSize(~static_cast<u64>(3));
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scLimited);
    const Result rc = creator.Create(out_path);
    if (rc != eInvalidCommandLineArguments)
    {
      out_detail = "expected eInvalidCommandLineArguments, got " + std::to_string((int)rc);
      return false;
    }
    return true;
  }, 5, detail);

  if (!ok)
  {
    std::cerr << "testBlockSizeOverflowSigfpe: " << detail << std::endl;
    return 1;
  }
  return 0;
}

static void WriteFirstByteFile(const std::string &path, size_t size, u8 first_byte) {
  std::vector<u8> data(size, 0);
  if (size > 0)
    data[0] = first_byte;
  std::ofstream file(path, std::ofstream::out | std::ofstream::binary);
  if (!data.empty())
    file.write(reinterpret_cast<const char *>(data.data()), (std::streamsize)data.size());
}

// Zero-byte source files must not trigger assert/heap-buffer-overflow in
// Par2CreatorSourceFile::Open or corrupt sibling hashes in ProcessData.
int testZeroByteSourceFiles() {
  TempDir dir;
  std::string err;
  if (!dir.Create(err))
  {
    std::cerr << "testZeroByteSourceFiles: " << err << std::endl;
    return 1;
  }

  const std::string empty_file = dir.Join("aaa_empty");
  const std::string nonempty_a = dir.Join("zzz_nonempty");
  const std::string nonempty_b = dir.Join("non2");

  // First bytes 30 and 130 (zero-padded to 4096) place aaa_empty first in
  // FileId sort order so deferhashcomputation in ProcessData visits the
  // zero-block file before a non-empty block.
  WriteFirstByteFile(empty_file, 0, 0);
  WriteFirstByteFile(nonempty_a, 4096, 30);
  WriteFirstByteFile(nonempty_b, 4096, 130);

  std::string detail_open;
  const bool open_ok = RunIsolated([&dir, &empty_file](std::string &out_detail) -> bool {
    dir.Disown();
    ProgressMeter<u64> progress(0, phHashing, 0);
    Par2CreatorSourceFile sf;
    if (!sf.Open(empty_file, 4096, false, false, "", progress, Backends()))
    {
      out_detail = "Par2CreatorSourceFile::Open returned false for 0-byte file";
      return false;
    }
    if (sf.BlockCount() != 0)
    {
      out_detail = "expected BlockCount()==0, got " + std::to_string(sf.BlockCount());
      return false;
    }
    sf.Close();
    return true;
  }, 2, detail_open);

  const std::string basepath = dir.BasePathWithSep();
  const std::string parname = dir.Join("zeroset");
  std::string detail_process;
  const bool process_ok = RunIsolated([&dir, &basepath, &parname, &empty_file, &nonempty_a, &nonempty_b](std::string &out_detail) -> bool {
    dir.Disown();
    Par2SetCreator creator;
    const Result res = creator.Process(
      smallestlimit,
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
      out_detail = "Par2SetCreator::Process returned " + std::to_string((int)res);
      return false;
    }

    Par2Verifier verifier(basepath);
    verifier.SetThreadCounts(1, 1);
    const Result add_res = verifier.AddPar2File(parname + ".par2", true);
    if (add_res != eSuccess)
    {
      out_detail = "AddPar2File returned " + std::to_string((int)add_res);
      return false;
    }
    const Result ver_res = verifier.Verify();
    if (ver_res != eSuccess)
    {
      out_detail = "Verify returned " + std::to_string((int)ver_res);
      return false;
    }
    return true;
  }, 2, detail_process);

  if (!open_ok || !process_ok)
  {
    if (!open_ok)
      std::cerr << "testZeroByteSourceFiles (Open): " << detail_open << std::endl;
    if (!process_ok)
      std::cerr << "testZeroByteSourceFiles (Process): " << detail_process << std::endl;
    return 1;
  }
  return 0;
}

int main() {
  if (test1()) {
    std::cerr << "FAILED: test1" << std::endl;
    return 1;
  }

  if (test2()) {
    std::cerr << "FAILED: test2" << std::endl;
    return 1;
  }

  if (test3()) {
    std::cerr << "FAILED: test3" << std::endl;
    return 1;
  }

  if (testScVariable32()) {
    std::cerr << "FAILED: testScVariable32" << std::endl;
    return 1;
  }

  if (testScVariableDuplicateVol()) {
    std::cerr << "FAILED: testScVariableDuplicateVol" << std::endl;
    return 1;
  }

  if (testZeroChunkSizeHang()) {
    std::cerr << "FAILED: testZeroChunkSizeHang" << std::endl;
    return 1;
  }

  if (testBlockSizeOverflowSigfpe()) {
    std::cerr << "FAILED: testBlockSizeOverflowSigfpe" << std::endl;
    return 1;
  }

  if (testZeroByteSourceFiles()) {
    std::cerr << "FAILED: testZeroByteSourceFiles" << std::endl;
    return 1;
  }

  std::cout << "SUCCESS: par2creator_test complete." << std::endl;

  return 0;
}
