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

#include <algorithm>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <list>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#ifdef _WIN32
#include <direct.h>
#include <process.h>
#else
#include <dirent.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include "libpar2internal.h"

using namespace par2;

namespace
{

typedef std::vector<u8> Bytes;

void AppendRaw(Bytes &out, const void *data, size_t size)
{
  const u8 *p = static_cast<const u8 *>(data);
  out.insert(out.end(), p, p + size);
}

void AppendLe32(Bytes &out, u32 value)
{
  leu32 v;
  v = value;
  AppendRaw(out, &v, sizeof(v));
}

void AppendLe64(Bytes &out, u64 value)
{
  leu64 v;
  v = value;
  AppendRaw(out, &v, sizeof(v));
}

void AppendZeros(Bytes &out, size_t count)
{
  out.insert(out.end(), count, 0);
}

void AppendPad4(Bytes &out, size_t unpadded_size)
{
  const size_t rem = unpadded_size & 3;
  if (rem != 0)
    AppendZeros(out, 4 - rem);
}

Bytes MakePattern(size_t size, u8 seed)
{
  Bytes data(size);
  u32 state = 0x13579bdfu ^ (static_cast<u32>(seed) * 0x9e3779b1u);
  for (size_t i = 0; i < size; ++i)
  {
    state = state * 1664525u + 1013904223u;
    data[i] = static_cast<u8>((state >> 24) ^ static_cast<u8>(i + seed));
  }
  return data;
}

Bytes Concat(const Bytes &a, const Bytes &b)
{
  Bytes out;
  out.reserve(a.size() + b.size());
  out.insert(out.end(), a.begin(), a.end());
  out.insert(out.end(), b.begin(), b.end());
  return out;
}

Bytes Concat4(const Bytes &a, const Bytes &b, const Bytes &c, const Bytes &d)
{
  return Concat(Concat(a, b), Concat(c, d));
}

Bytes XorBytes(const Bytes &a, const Bytes &b)
{
  const size_t n = std::min(a.size(), b.size());
  Bytes out(n, 0);
  for (size_t i = 0; i < n; ++i)
    out[i] = static_cast<u8>(a[i] ^ b[i]);
  return out;
}

MD5Hash ComputeMd5(const void *data, size_t size)
{
  MD5Context ctx;
  ctx.Update(data, size);
  MD5Hash hash;
  ctx.Final(hash);
  return hash;
}

MD5Hash ComputeMd5(const Bytes &data)
{
  return ComputeMd5(data.empty() ? nullptr : data.data(), data.size());
}

u32 ComputeBlockCrc(const Bytes &padded_block)
{
  return ~0u ^ CRCUpdateBlock(~0u, padded_block.size(), padded_block.data());
}

Bytes PadBlock(const u8 *data, size_t length, size_t blocksize)
{
  Bytes padded(blocksize, 0);
  if (length > 0)
    memcpy(padded.data(), data, std::min(length, blocksize));
  return padded;
}

Bytes BuildPacket(const PACKETTYPE &type, const MD5Hash &setid, const Bytes &body)
{
  PACKET_HEADER header;
  memset(&header, 0, sizeof(header));
  header.magic = packet_magic;
  header.length = static_cast<u64>(sizeof(PACKET_HEADER) + body.size());
  header.setid = setid;
  header.type = type;

  MD5Context ctx;
  ctx.Update(&header.setid, sizeof(PACKET_HEADER) - offsetof(PACKET_HEADER, setid));
  if (!body.empty())
    ctx.Update(body.data(), body.size());
  ctx.Final(header.hash);

  Bytes packet;
  packet.reserve(sizeof(PACKET_HEADER) + body.size());
  AppendRaw(packet, &header, sizeof(header));
  AppendRaw(packet, body.data(), body.size());
  return packet;
}

Bytes BuildMainPacket(u64 blocksize,
                      u32 recoverable_count,
                      const std::vector<MD5Hash> &fileids,
                      MD5Hash *out_setid)
{
  Bytes body;
  AppendLe64(body, blocksize);
  AppendLe32(body, recoverable_count);
  for (size_t i = 0; i < fileids.size(); ++i)
    AppendRaw(body, fileids[i].hash, sizeof(fileids[i].hash));

  const MD5Hash setid = ComputeMd5(body);
  if (out_setid != nullptr)
    *out_setid = setid;

  return BuildPacket(mainpacket_type, setid, body);
}

MD5Hash ComputeFileId(const MD5Hash &hash16k, u64 filesize, const std::string &name)
{
  Bytes id_data;
  AppendRaw(id_data, hash16k.hash, sizeof(hash16k.hash));
  AppendLe64(id_data, filesize);
  AppendRaw(id_data, name.data(), name.size());
  return ComputeMd5(id_data);
}

Bytes BuildDescriptionPacket(const MD5Hash &setid,
                             const std::string &name,
                             const Bytes &data,
                             MD5Hash *out_fileid)
{
  const u64 filesize = static_cast<u64>(data.size());
  const MD5Hash hashfull = ComputeMd5(data);
  const size_t len16k = std::min<size_t>(data.size(), 16384);
  const MD5Hash hash16k = ComputeMd5(data.empty() ? nullptr : data.data(), len16k);
  const MD5Hash fileid = ComputeFileId(hash16k, filesize, name);

  if (out_fileid != nullptr)
    *out_fileid = fileid;

  Bytes body;
  AppendRaw(body, fileid.hash, sizeof(fileid.hash));
  AppendRaw(body, hashfull.hash, sizeof(hashfull.hash));
  AppendRaw(body, hash16k.hash, sizeof(hash16k.hash));
  AppendLe64(body, filesize);
  AppendRaw(body, name.data(), name.size());
  AppendPad4(body, name.size());

  return BuildPacket(filedescriptionpacket_type, setid, body);
}

Bytes BuildVerificationPacket(const MD5Hash &setid,
                              const MD5Hash &fileid,
                              const Bytes &data,
                              size_t blocksize)
{
  Bytes body;
  AppendRaw(body, fileid.hash, sizeof(fileid.hash));

  for (size_t offset = 0; offset < data.size(); offset += blocksize)
  {
    const size_t remaining = data.size() - offset;
    const Bytes padded = PadBlock(data.data() + offset, remaining, blocksize);
    const MD5Hash hash = ComputeMd5(padded);
    const u32 crc = ComputeBlockCrc(padded);
    AppendRaw(body, hash.hash, sizeof(hash.hash));
    AppendLe32(body, crc);
  }

  return BuildPacket(fileverificationpacket_type, setid, body);
}

Bytes BuildRecoveryPacket(const MD5Hash &setid, u32 exponent, const Bytes &data)
{
  Bytes body;
  AppendLe32(body, exponent);
  AppendRaw(body, data.data(), data.size());
  return BuildPacket(recoveryblockpacket_type, setid, body);
}

bool WriteFile(const std::string &path, const Bytes &data)
{
  DiskFile file;
  if (!file.Create(path, static_cast<u64>(data.size())))
    return false;
  if (!data.empty() && !file.Write(0, data.data(), data.size()))
  {
    file.Close();
    return false;
  }
  return file.Close();
}

bool ReadFile(const std::string &path, Bytes &out)
{
  DiskFile file;
  if (!file.Open(path))
    return false;
  const u64 size = file.FileSize();
  out.assign(static_cast<size_t>(size), 0);
  const bool ok = (size == 0) || file.Read(0, out.data(), static_cast<size_t>(size));
  file.Close();
  return ok;
}

bool MakeDirectoryPath(const std::string &path)
{
#ifdef _WIN32
  std::wstring wpath;
  if (!utf8::Utf8ToWide(path, wpath))
    return false;
  return _wmkdir(wpath.c_str()) == 0;
#else
  return mkdir(path.c_str(), 0700) == 0;
#endif
}

bool RemoveDirectoryPath(const std::string &path)
{
#ifdef _WIN32
  std::wstring wpath;
  if (!utf8::Utf8ToWide(path, wpath))
    return false;
  return _wrmdir(wpath.c_str()) == 0;
#else
  return rmdir(path.c_str()) == 0;
#endif
}

#ifdef _WIN32
bool DeleteFilePath(const std::string &path)
{
  DiskFile file;
  if (!file.Open(path))
    return false;
  file.Close();
  return file.Delete();
}
#endif

void RemoveTree(const std::string &path)
{
#ifdef _WIN32
  std::unique_ptr<std::list<std::string> > files =
      DiskFile::FindFiles(path, "*", false, false);
  if (files)
  {
    for (std::list<std::string>::const_iterator it = files->begin();
         it != files->end();
         ++it)
    {
      DeleteFilePath(*it);
    }
  }
  std::unique_ptr<std::list<std::string> > dirs =
      DiskFile::FindDirectories(path);
  if (dirs)
  {
    for (std::list<std::string>::const_iterator it = dirs->begin();
         it != dirs->end();
         ++it)
    {
      RemoveTree(*it);
    }
  }
  RemoveDirectoryPath(path);
#else
  struct stat st;
  if (lstat(path.c_str(), &st) != 0)
    return;

  if (S_ISDIR(st.st_mode))
  {
    DIR *dirp = opendir(path.c_str());
    if (dirp != nullptr)
    {
      struct dirent *entry = nullptr;
      while ((entry = readdir(dirp)) != nullptr)
      {
        const std::string name = entry->d_name;
        if (name == "." || name == "..")
          continue;
        RemoveTree(path + "/" + name);
      }
      closedir(dirp);
    }
    RemoveDirectoryPath(path);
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
  explicit TempDir(const std::string &label)
  {
#ifdef _WIN32
    static unsigned counter = 0;
    const std::string base = DiskFile::GetCanonicalPathname(".");
    path_ = base + PATHSEP + "par2_repair_extra_bugs_" + label + "_" +
            std::to_string(_getpid()) + "_" + std::to_string(++counter);
    if (MakeDirectoryPath(path_))
      valid_ = true;
#else
    std::string tmpl = "/tmp/par2_repair_extra_bugs_" + label + "_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    if (mkdtemp(buf.data()) != nullptr)
    {
      path_ = buf.data();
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

  bool Valid() const { return valid_; }
  const std::string &Path() const { return path_; }

  std::string Join(const std::string &name) const
  {
    return path_ + PATHSEP + name;
  }

private:
  std::string path_;
  bool valid_ = false;
};

struct FileSpec
{
  std::string desc_name;
  Bytes data;
  bool recoverable = true;
  bool include_ifsc = true;
};

bool WritePar2Set(const std::string &par_path,
                  u64 blocksize,
                  const std::vector<FileSpec> &specs,
                  const std::vector<std::pair<u32, Bytes> > &recovery_blocks)
{
  std::vector<MD5Hash> fileids(specs.size());
  u32 recoverable_count = 0;

  const MD5Hash zero_setid = {};
  for (size_t i = 0; i < specs.size(); ++i)
  {
    if (specs[i].recoverable)
      ++recoverable_count;
    BuildDescriptionPacket(zero_setid, specs[i].desc_name, specs[i].data, &fileids[i]);
  }

  MD5Hash setid = {};
  Bytes stream = BuildMainPacket(blocksize, recoverable_count, fileids, &setid);

  for (size_t i = 0; i < specs.size(); ++i)
  {
    MD5Hash fid = {};
    const Bytes desc = BuildDescriptionPacket(setid, specs[i].desc_name, specs[i].data, &fid);
    stream.insert(stream.end(), desc.begin(), desc.end());

    if (specs[i].include_ifsc)
    {
      const Bytes ifsc = BuildVerificationPacket(setid, fid, specs[i].data, static_cast<size_t>(blocksize));
      stream.insert(stream.end(), ifsc.begin(), ifsc.end());
    }
  }

  for (size_t i = 0; i < recovery_blocks.size(); ++i)
  {
    const Bytes rec = BuildRecoveryPacket(setid, recovery_blocks[i].first, recovery_blocks[i].second);
    stream.insert(stream.end(), rec.begin(), rec.end());
  }

  return WriteFile(par_path, stream);
}

void FlushAllOutput()
{
  std::cout.flush();
  std::cerr.flush();
  fflush(stdout);
  fflush(stderr);
}

template <typename Fn>
bool RunForkGuarded(const std::string &name, Fn fn)
{
#ifndef _WIN32
  FlushAllOutput();
  const pid_t pid = fork();
  if (pid < 0)
  {
    std::cout << "FAIL " << name << ": fork failed (errno=" << errno << ")\n";
    return false;
  }
  if (pid == 0)
  {
    const bool ok = fn();
    FlushAllOutput();
    _exit(ok ? 0 : 1);
  }

  int status = 0;
  pid_t waited = -1;
  do
  {
    waited = waitpid(pid, &status, 0);
  } while (waited < 0 && errno == EINTR);

  if (waited != pid)
  {
    std::cout << "FAIL " << name << ": waitpid failed (errno=" << errno << ")\n";
    return false;
  }
  if (WIFSIGNALED(status))
  {
    std::cout << "FAIL " << name << ": killed by signal " << WTERMSIG(status) << "\n";
    return false;
  }
  if (WIFEXITED(status))
    return WEXITSTATUS(status) == 0;

  std::cout << "FAIL " << name << ": unexpected child wait status\n";
  return false;
#else
  (void)name;
  return fn();
#endif
}

// Bug 1: VerifyInPlaceFile dereferences a null VerificationPacket pointer
// when a damaged file without IFSC is repaired in place using SetDamagedRanges.
bool TestVerifyInPlaceNullIfscSigsegv()
{
  TempDir tmp("null_ifsc");
  if (!tmp.Valid())
  {
    std::cout << "FAIL verify_inplace_null_ifsc_sigsegv: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 512;
  const Bytes d0 = MakePattern(blocksize, 11);
  const Bytes d1 = MakePattern(blocksize, 12);
  const Bytes orig = Concat(d0, d1);
  const Bytes rec0 = XorBytes(d0, d1);

  Bytes damaged = orig;
  damaged[0] ^= 0xff;
  damaged[768] ^= 0xff;

  const std::string par_path = tmp.Join("set.par2");
  const std::string file_path = tmp.Join("f0.bin");

  std::vector<FileSpec> specs;
  specs.push_back({"f0.bin", orig, true, false});

  std::vector<std::pair<u32, Bytes> > recs;
  recs.push_back({0u, rec0});

  if (!WritePar2Set(par_path, blocksize, specs, recs) ||
      !WriteFile(file_path, damaged))
  {
    std::cout << "FAIL verify_inplace_null_ifsc_sigsegv: failed to write fixtures\n";
    return false;
  }

  const bool ok = RunForkGuarded("verify_inplace_null_ifsc_sigsegv", [&]() {
    Par2Verifier verifier(tmp.Path());
    verifier.SetInPlaceRepair(true);
    verifier.SetThreadCounts(1, 1);
    if (!verifier.SetDamagedRanges("f0.bin", {{0, 2}, {768, 2}}))
    {
      std::cout << "FAIL verify_inplace_null_ifsc_sigsegv: SetDamagedRanges failed\n";
      return false;
    }
    if (verifier.AddPar2File(par_path) != eSuccess)
    {
      std::cout << "FAIL verify_inplace_null_ifsc_sigsegv: AddPar2File failed\n";
      return false;
    }

    const Result vr = verifier.Verify();
    const Result rr = verifier.Repair(true);
    if (rr == eSuccess)
    {
      std::cout << "PASS verify_inplace_null_ifsc_sigsegv\n";
      return true;
    }

    std::cout << "FAIL verify_inplace_null_ifsc_sigsegv: verify=" << static_cast<int>(vr)
              << " repair=" << static_cast<int>(rr) << "\n";
    return false;
  });

  return ok;
}

// Bug 2: RenameTargetFiles safety checks.
bool TestRenameTargetFilesSafety()
{
#ifdef _WIN32
  std::cout << "PASS rename_target_files_safety: skipped on Windows\n";
  return true;
#else
  bool ok = true;

  // 2A: Renaming a verified copy must not overwrite an unscanned target file.
  {
    TempDir tmp("rename_unscanned");
    if (!tmp.Valid())
    {
      std::cout << "FAIL rename_target_files_safety (2A): failed to create temp dir\n";
      ok = false;
    }
    else
    {
      const size_t blocksize = 512;
      const Bytes valid = MakePattern(blocksize, 21);
      const std::string precious_str = "PRECIOUS";
      const Bytes precious(precious_str.begin(), precious_str.end());

      const std::string par_path = tmp.Join("set.par2");
      const std::string target_path = tmp.Join("target.bin");
      const std::string copy_path = tmp.Join("copy.bin");

      std::vector<FileSpec> specs;
      specs.push_back({"target.bin", valid, true, true});

      if (!WritePar2Set(par_path, blocksize, specs, {}) ||
          !WriteFile(target_path, precious) ||
          !WriteFile(copy_path, valid))
      {
        std::cout << "FAIL rename_target_files_safety (2A): failed to write fixtures\n";
        ok = false;
      }
      else
      {
        Par2Verifier verifier(tmp.Path());
        if (verifier.AddPar2File(par_path) != eSuccess)
        {
          std::cout << "FAIL rename_target_files_safety (2A): AddPar2File failed\n";
          ok = false;
        }
        else
        {
          verifier.VerifyFile(copy_path);
          const Result r = verifier.Repair();
          Bytes after;
          const bool read_ok = ReadFile(target_path, after);
          if (r == eFileIOError && read_ok && after == precious)
          {
            std::cout << "PASS rename_target_files_safety (2A)\n";
          }
          else
          {
            std::cout << "FAIL rename_target_files_safety (2A): expected repair="
                      << static_cast<int>(eFileIOError) << " and target untouched, got repair="
                      << static_cast<int>(r) << " target_size=" << after.size()
                      << " untouched=" << ((read_ok && after == precious) ? "true" : "false") << "\n";
            ok = false;
          }
        }
      }
    }
  }

  // 2B: Two missing entries translating to the same POSIX path must not abort
  // on diskFileMap.Insert assertion during RenameTargetFiles.
  {
    TempDir tmp("rename_collide");
    if (!tmp.Valid())
    {
      std::cout << "FAIL rename_target_files_safety (2B): failed to create temp dir\n";
      ok = false;
    }
    else
    {
      const size_t blocksize = 512;
      const Bytes data1 = MakePattern(blocksize, 22);
      const Bytes data2 = MakePattern(blocksize, 23);

      const std::string sub_dir = tmp.Join("sub");
      const std::string par_path = tmp.Join("set.par2");
      const std::string copy1_path = tmp.Join("copy1.bin");
      const std::string copy2_path = tmp.Join("copy2.bin");

      std::vector<FileSpec> specs;
      specs.push_back({"sub\\file.bin", data1, true, true});
      specs.push_back({"sub/file.bin", data2, true, true});

      if (!MakeDirectoryPath(sub_dir) ||
          !WritePar2Set(par_path, blocksize, specs, {}) ||
          !WriteFile(copy1_path, data1) ||
          !WriteFile(copy2_path, data2))
      {
        std::cout << "FAIL rename_target_files_safety (2B): failed to write fixtures\n";
        ok = false;
      }
      else
      {
        const bool ok_2b = RunForkGuarded("rename_target_files_safety (2B)", [&]() {
          Par2Verifier verifier(tmp.Path());
          if (verifier.AddPar2File(par_path) != eSuccess)
          {
            std::cout << "FAIL rename_target_files_safety (2B): AddPar2File failed\n";
            return false;
          }
          verifier.Verify({copy1_path, copy2_path});
          verifier.Repair();
          std::cout << "PASS rename_target_files_safety (2B)\n";
          return true;
        });
        ok = ok_2b && ok;
      }
    }
  }

  return ok;
#endif
}

// Bug 3: In-place repair does not check HasLinkedDirectory before opening and
// writing through a symlinked subdirectory.
bool TestInPlaceRepairSymlinkDirEscape()
{
#ifdef _WIN32
  std::cout << "PASS inplace_repair_symlink_dir_escape: skipped on Windows\n";
  return true;
#else
  TempDir tmp("symlink_escape");
  if (!tmp.Valid())
  {
    std::cout << "FAIL inplace_repair_symlink_dir_escape: failed to create temp dir\n";
    return false;
  }

  const std::string base_dir = tmp.Join("base");
  const std::string outside_dir = tmp.Join("outside");
  const std::string link_dir = base_dir + "/sub";
  const std::string par_path = base_dir + "/set.par2";
  const std::string outside_file = outside_dir + "/data.bin";

  const size_t blocksize = 512;
  const Bytes d0 = MakePattern(blocksize, 31);
  const Bytes d1 = MakePattern(blocksize, 32);
  const Bytes orig = Concat(d0, d1);
  const Bytes rec0 = XorBytes(d0, d1);

  Bytes corrupted = orig;
  corrupted[0] ^= 0xff;

  std::vector<FileSpec> specs;
  specs.push_back({"sub/data.bin", orig, true, true});

  std::vector<std::pair<u32, Bytes> > recs;
  recs.push_back({0u, rec0});

  if (!MakeDirectoryPath(base_dir) ||
      !MakeDirectoryPath(outside_dir) ||
      !WritePar2Set(par_path, blocksize, specs, recs) ||
      !WriteFile(outside_file, corrupted) ||
      symlink(outside_dir.c_str(), link_dir.c_str()) != 0)
  {
    std::cout << "FAIL inplace_repair_symlink_dir_escape: failed to write fixtures\n";
    return false;
  }

  return RunForkGuarded("inplace_repair_symlink_dir_escape", [&]() {
    Par2Verifier verifier(base_dir);
    verifier.SetInPlaceRepair(true);
    if (verifier.AddPar2File(par_path) != eSuccess)
    {
      std::cout << "FAIL inplace_repair_symlink_dir_escape: AddPar2File failed\n";
      return false;
    }

    verifier.Verify();
    const Result r = verifier.Repair();

    Bytes after;
    const bool read_ok = ReadFile(outside_file, after);
    if (r != eSuccess && read_ok && after == corrupted)
    {
      std::cout << "PASS inplace_repair_symlink_dir_escape\n";
      return true;
    }

    std::cout << "FAIL inplace_repair_symlink_dir_escape: expected failure and outside file untouched, got repair="
              << static_cast<int>(r) << " untouched="
              << ((read_ok && after == corrupted) ? "true" : "false") << "\n";
    return false;
  });
#endif
}

// Bug 4: VerificationHashTable::FindMatch fails to reclaim duplicate blocks in
// the same-hash chain when another file already claimed them.
bool TestFindMatchSameBlocksReclaim()
{
  bool ok = true;

  const size_t blocksize = 512;
  const Bytes z(blocksize, 0);
  const Bytes a0 = MakePattern(blocksize, 41);
  const Bytes a2 = MakePattern(blocksize, 42);
  const Bytes b0 = MakePattern(blocksize, 43);
  const Bytes b2 = MakePattern(blocksize, 44);
  const Bytes junk = MakePattern(blocksize, 45);

  const Bytes file_a = Concat(Concat(a0, z), a2);
  const Bytes file_b = Concat(Concat(b0, z), b2);
  const Bytes bad_a = Concat(Concat(z, z), junk);

  // 4A: Intact b.bin scanned single-threaded after damaged a.bin.
  {
    TempDir tmp("same_blocks_4a");
    if (!tmp.Valid())
    {
      std::cout << "FAIL findmatch_same_blocks_reclaim (4A): failed to create temp dir\n";
      ok = false;
    }
    else
    {
      const std::string par_path = tmp.Join("set.par2");
      const std::string a_path = tmp.Join("a.bin");
      const std::string b_path = tmp.Join("b.bin");

      std::vector<FileSpec> specs;
      specs.push_back({"a.bin", file_a, true, true});
      specs.push_back({"b.bin", file_b, true, true});

      if (!WritePar2Set(par_path, blocksize, specs, {}) ||
          !WriteFile(a_path, bad_a) ||
          !WriteFile(b_path, file_b))
      {
        std::cout << "FAIL findmatch_same_blocks_reclaim (4A): failed to write fixtures\n";
        ok = false;
      }
      else
      {
        Par2Verifier verifier(tmp.Path());
        if (verifier.AddPar2File(par_path) != eSuccess)
        {
          std::cout << "FAIL findmatch_same_blocks_reclaim (4A): AddPar2File failed\n";
          ok = false;
        }
        else
        {
          verifier.SetThreadCounts(1, 1);
          verifier.Verify();

          Par2VerifyResult vr;
          if (verifier.GetVerifyResult(&vr) && vr.completefilecount == 1)
          {
            std::cout << "PASS findmatch_same_blocks_reclaim (4A)\n";
          }
          else
          {
            std::cout << "FAIL findmatch_same_blocks_reclaim (4A): expected complete=1, got complete="
                      << vr.completefilecount << " damaged=" << vr.damagedfilecount
                      << " missing=" << vr.missingfilecount << "\n";
            ok = false;
          }
        }
      }
    }
  }

  // 4B: Intact b.bin renamed to extra_b.bin, scanned with (4, 4) threads.
  {
    TempDir tmp("same_blocks_4b");
    if (!tmp.Valid())
    {
      std::cout << "FAIL findmatch_same_blocks_reclaim (4B): failed to create temp dir\n";
      ok = false;
    }
    else
    {
      const std::string par_path = tmp.Join("set.par2");
      const std::string a_path = tmp.Join("a.bin");
      const std::string extra_b_path = tmp.Join("extra_b.bin");

      std::vector<FileSpec> specs;
      specs.push_back({"a.bin", file_a, true, true});
      specs.push_back({"b.bin", file_b, true, true});

      if (!WritePar2Set(par_path, blocksize, specs, {}) ||
          !WriteFile(a_path, bad_a) ||
          !WriteFile(extra_b_path, file_b))
      {
        std::cout << "FAIL findmatch_same_blocks_reclaim (4B): failed to write fixtures\n";
        ok = false;
      }
      else
      {
        const bool ok_4b = RunForkGuarded("findmatch_same_blocks_reclaim (4B)", [&]() {
          Par2Verifier verifier(tmp.Path());
          if (verifier.AddPar2File(par_path) != eSuccess)
          {
            std::cout << "FAIL findmatch_same_blocks_reclaim (4B): AddPar2File failed\n";
            return false;
          }

          verifier.SetThreadCounts(4, 4);
          verifier.Verify({extra_b_path});

          Par2VerifyResult vr;
          if (verifier.GetVerifyResult(&vr) && vr.renamedfilecount == 1)
          {
            std::cout << "PASS findmatch_same_blocks_reclaim (4B)\n";
            return true;
          }

          std::cout << "FAIL findmatch_same_blocks_reclaim (4B): expected renamed=1, got renamed="
                    << vr.renamedfilecount << " complete=" << vr.completefilecount
                    << " missing=" << vr.missingfilecount << "\n";
          return false;
        });
        ok = ok_4b && ok;
      }
    }
  }

  return ok;
}

// Bug 5: Unverifiable file matching and FileHasher boundary bugs.
bool TestUnverifiableFileMatching()
{
  bool ok = true;

  // 5A: Rename-only mode fails to match a renamed non-recoverable unverifiable file.
  {
    TempDir tmp("unverif_5a");
    if (!tmp.Valid())
    {
      std::cout << "FAIL unverifiable_file_matching (5A): failed to create temp dir\n";
      ok = false;
    }
    else
    {
      const size_t blocksize = 512;
      const Bytes a_data = MakePattern(blocksize, 51);
      const Bytes b_data = MakePattern(blocksize, 52);

      const std::string par_path = tmp.Join("set.par2");
      const std::string a_path = tmp.Join("a.bin");
      const std::string wrong_b_path = tmp.Join("wrong_b.bin");

      std::vector<FileSpec> specs;
      specs.push_back({"a.bin", a_data, true, true});
      specs.push_back({"b.bin", b_data, false, false});

      if (!WritePar2Set(par_path, blocksize, specs, {}) ||
          !WriteFile(a_path, a_data) ||
          !WriteFile(wrong_b_path, b_data))
      {
        std::cout << "FAIL unverifiable_file_matching (5A): failed to write fixtures\n";
        ok = false;
      }
      else
      {
        Par2Verifier verifier(tmp.Path());
        if (verifier.AddPar2File(par_path) != eSuccess)
        {
          std::cout << "FAIL unverifiable_file_matching (5A): AddPar2File failed\n";
          ok = false;
        }
        else
        {
          verifier.SetRenameOnly(true);
          const Result r = verifier.Verify({wrong_b_path});

          Par2VerifyResult vr;
          if (verifier.GetVerifyResult(&vr) && r == eRepairPossible && vr.renamedfilecount == 1)
          {
            std::cout << "PASS unverifiable_file_matching (5A)\n";
          }
          else
          {
            std::cout << "FAIL unverifiable_file_matching (5A): expected result="
                      << static_cast<int>(eRepairPossible) << " renamed=1, got result="
                      << static_cast<int>(r) << " renamed=" << vr.renamedfilecount << "\n";
            ok = false;
          }
        }
      }
    }
  }

  // 5B: FileHasher::GetHashes skips setting hashfull when filesize == 16384
  // and wholefile is false.
  {
    const Bytes data = MakePattern(16384, 53);
    const MD5Hash expected = ComputeMd5(data);

    MD5Hash hfull;
    MD5Hash h16k;
    memset(hfull.hash, 0xaa, sizeof(hfull.hash));
    memset(h16k.hash, 0x55, sizeof(h16k.hash));

    FileHasher fh(Backends(), false);
    fh.Update(0, data.data(), data.size());
    fh.GetHashes(16384, hfull, h16k);

    const bool hashfull_ok = (hfull == expected);
    if (hashfull_ok && hfull == h16k)
    {
      std::cout << "PASS unverifiable_file_matching (5B)\n";
    }
    else
    {
      std::cout << "FAIL unverifiable_file_matching (5B): hashfull_ok="
                << (hashfull_ok ? "true" : "false")
                << " hfull_eq_h16k=" << ((hfull == h16k) ? "true" : "false") << "\n";
      ok = false;
    }
  }

  // 5C: Unverifiable b.bin stored at a.bin sharing block 0 (4096B) with a.bin
  // is not matched when scanning with (2, 2) threads.
  {
    TempDir tmp("unverif_5c");
    if (!tmp.Valid())
    {
      std::cout << "FAIL unverifiable_file_matching (5C): failed to create temp dir\n";
      ok = false;
    }
    else
    {
      const size_t blocksize = 4096;
      const Bytes s0 = MakePattern(blocksize, 54);
      const Bytes a_data = Concat4(s0,
                                   MakePattern(blocksize, 55),
                                   MakePattern(blocksize, 56),
                                   MakePattern(blocksize, 57));
      const Bytes b_data = Concat4(s0,
                                   MakePattern(blocksize, 58),
                                   MakePattern(blocksize, 59),
                                   MakePattern(blocksize, 60));

      const std::string par_path = tmp.Join("set.par2");
      const std::string a_path = tmp.Join("a.bin");

      std::vector<FileSpec> specs;
      specs.push_back({"a.bin", a_data, true, true});
      specs.push_back({"b.bin", b_data, false, false});

      if (!WritePar2Set(par_path, blocksize, specs, {}) ||
          !WriteFile(a_path, b_data))
      {
        std::cout << "FAIL unverifiable_file_matching (5C): failed to write fixtures\n";
        ok = false;
      }
      else
      {
        Par2Verifier verifier(tmp.Path());
        if (verifier.AddPar2File(par_path) != eSuccess)
        {
          std::cout << "FAIL unverifiable_file_matching (5C): AddPar2File failed\n";
          ok = false;
        }
        else
        {
          verifier.SetThreadCounts(2, 2);
          verifier.Verify();

          Par2VerifyResult vr;
          if (verifier.GetVerifyResult(&vr) && vr.renamedfilecount == 1 && vr.missingfilecount == 0)
          {
            std::cout << "PASS unverifiable_file_matching (5C)\n";
          }
          else
          {
            std::cout << "FAIL unverifiable_file_matching (5C): expected renamed=1 missing=0, got renamed="
                      << vr.renamedfilecount << " missing=" << vr.missingfilecount
                      << " complete=" << vr.completefilecount << "\n";
            ok = false;
          }
        }
      }
    }
  }

  return ok;
}

// Bug 6: ScanDataFile shifts skipleaway left by 1 without overflow protection,
// so 1ULL << 63 wraps scandistance to 0.
bool TestScanDataFileSkipleawayOverflow()
{
  TempDir tmp("skipleaway_overflow");
  if (!tmp.Valid())
  {
    std::cout << "FAIL scan_data_file_skipleaway_overflow: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 512;
  const Bytes data = MakePattern(blocksize * 4, 61);
  const Bytes shifted = Concat(MakePattern(10, 62), data);

  const std::string par_path = tmp.Join("set.par2");
  const std::string data_path = tmp.Join("data.bin");

  std::vector<FileSpec> specs;
  specs.push_back({"data.bin", data, true, true});

  if (!WritePar2Set(par_path, blocksize, specs, {}) ||
      !WriteFile(data_path, shifted))
  {
    std::cout << "FAIL scan_data_file_skipleaway_overflow: failed to write fixtures\n";
    return false;
  }

  Par2Verifier verifier(tmp.Path());
  if (verifier.AddPar2File(par_path) != eSuccess)
  {
    std::cout << "FAIL scan_data_file_skipleaway_overflow: AddPar2File failed\n";
    return false;
  }

  verifier.SetDataSkipping(true, 1ULL << 63);
  verifier.Verify();

  Par2VerifyResult vr;
  if (verifier.GetVerifyResult(&vr) && vr.availableblockcount == 4)
  {
    std::cout << "PASS scan_data_file_skipleaway_overflow\n";
    return true;
  }

  std::cout << "FAIL scan_data_file_skipleaway_overflow: expected avail=4, got avail="
            << vr.availableblockcount << " missing=" << vr.missingblockcount << "\n";
  return false;
}

} // namespace

int main()
{
  bool all_ok = true;
  all_ok = TestVerifyInPlaceNullIfscSigsegv() && all_ok;
  all_ok = TestRenameTargetFilesSafety() && all_ok;
  all_ok = TestInPlaceRepairSymlinkDirEscape() && all_ok;
  all_ok = TestFindMatchSameBlocksReclaim() && all_ok;
  all_ok = TestUnverifiableFileMatching() && all_ok;
  all_ok = TestScanDataFileSkipleawayOverflow() && all_ok;
  return all_ok ? 0 : 1;
}
