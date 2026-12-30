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
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

const char *ResultName(Result r)
{
  switch (r)
  {
  case eSuccess:                     return "eSuccess";
  case eRepairPossible:              return "eRepairPossible";
  case eRepairNotPossible:           return "eRepairNotPossible";
  case eInvalidCommandLineArguments: return "eInvalidCommandLineArguments";
  case eInsufficientCriticalData:    return "eInsufficientCriticalData";
  case eRepairFailed:                return "eRepairFailed";
  case eFileIOError:                 return "eFileIOError";
  case eLogicError:                  return "eLogicError";
  case eMemoryError:                 return "eMemoryError";
  case eCancelled:                   return "eCancelled";
  }
  return "unknown";
}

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

bool OverwriteFile(const std::string &path, const Bytes &data)
{
  DiskFile existing;
  if (existing.Open(path))
  {
    existing.Close();
    if (!existing.Delete())
      return false;
  }
  return WriteFile(path, data);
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

bool FileExists(const std::string &path)
{
  return DiskFile::FileExists(path);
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
    chmod(path.c_str(), 0755);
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
    path_ = base + PATHSEP + "par2_repair_api_p3_" + label + "_" +
            std::to_string(_getpid()) + "_" + std::to_string(++counter);
    if (MakeDirectoryPath(path_))
      valid_ = true;
#else
    std::string tmpl = "/tmp/par2_repair_api_p3_" + label + "_XXXXXX";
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

#ifndef _WIN32
class ModeGuard
{
public:
  ModeGuard(const std::string &path, mode_t restore_mode)
  : path_(path)
  , restore_mode_(restore_mode)
  , active_(true)
  {
  }

  ~ModeGuard()
  {
    Restore();
  }

  ModeGuard(const ModeGuard &) = delete;
  ModeGuard &operator=(const ModeGuard &) = delete;

  void Restore()
  {
    if (active_)
    {
      chmod(path_.c_str(), restore_mode_);
      active_ = false;
    }
  }

private:
  std::string path_;
  mode_t restore_mode_;
  bool active_;
};
#endif

struct FileSpec
{
  std::string desc_name;
  Bytes data;
  bool recoverable = true;
  bool include_ifsc = true;
};

bool WritePar2Split(const std::string &main_par_path,
                    const std::string &vol_par_path,
                    u64 blocksize,
                    const std::vector<FileSpec> &specs,
                    const std::vector<std::pair<u32, Bytes> > &recovery_blocks)
{
  std::vector<MD5Hash> fileids;
  u32 recoverable_count = 0;

  for (size_t i = 0; i < specs.size(); ++i)
  {
    const FileSpec &spec = specs[i];
    const size_t len16k = std::min<size_t>(spec.data.size(), 16384);
    const MD5Hash hash16k = ComputeMd5(spec.data.empty() ? nullptr : spec.data.data(), len16k);
    fileids.push_back(ComputeFileId(hash16k, static_cast<u64>(spec.data.size()), spec.desc_name));
    if (spec.recoverable)
      ++recoverable_count;
  }

  MD5Hash setid;
  Bytes main_bytes = BuildMainPacket(blocksize, recoverable_count, fileids, &setid);

  for (size_t i = 0; i < specs.size(); ++i)
  {
    const FileSpec &spec = specs[i];
    MD5Hash fileid;
    Bytes desc = BuildDescriptionPacket(setid, spec.desc_name, spec.data, &fileid);
    AppendRaw(main_bytes, desc.data(), desc.size());

    if (spec.recoverable && spec.include_ifsc)
    {
      Bytes ifsc = BuildVerificationPacket(setid, fileid, spec.data, static_cast<size_t>(blocksize));
      AppendRaw(main_bytes, ifsc.data(), ifsc.size());
    }
  }

  Bytes vol_bytes;
  for (size_t i = 0; i < recovery_blocks.size(); ++i)
  {
    Bytes rec = BuildRecoveryPacket(setid, recovery_blocks[i].first, recovery_blocks[i].second);
    AppendRaw(vol_bytes, rec.data(), rec.size());
  }

  if (!WriteFile(main_par_path, main_bytes))
    return false;
  if (!vol_par_path.empty() && !WriteFile(vol_par_path, vol_bytes))
    return false;
  return true;
}

bool WritePar2Set(const std::string &par_path,
                  u64 blocksize,
                  const std::vector<FileSpec> &specs,
                  const std::vector<std::pair<u32, Bytes> > &recovery_blocks)
{
  std::vector<MD5Hash> fileids;
  u32 recoverable_count = 0;

  for (size_t i = 0; i < specs.size(); ++i)
  {
    const FileSpec &spec = specs[i];
    const size_t len16k = std::min<size_t>(spec.data.size(), 16384);
    const MD5Hash hash16k = ComputeMd5(spec.data.empty() ? nullptr : spec.data.data(), len16k);
    fileids.push_back(ComputeFileId(hash16k, static_cast<u64>(spec.data.size()), spec.desc_name));
    if (spec.recoverable)
      ++recoverable_count;
  }

  MD5Hash setid;
  Bytes out = BuildMainPacket(blocksize, recoverable_count, fileids, &setid);

  for (size_t i = 0; i < specs.size(); ++i)
  {
    const FileSpec &spec = specs[i];
    MD5Hash fileid;
    Bytes desc = BuildDescriptionPacket(setid, spec.desc_name, spec.data, &fileid);
    AppendRaw(out, desc.data(), desc.size());

    if (spec.recoverable && spec.include_ifsc)
    {
      Bytes ifsc = BuildVerificationPacket(setid, fileid, spec.data, static_cast<size_t>(blocksize));
      AppendRaw(out, ifsc.data(), ifsc.size());
    }
  }

  for (size_t i = 0; i < recovery_blocks.size(); ++i)
  {
    Bytes rec = BuildRecoveryPacket(setid, recovery_blocks[i].first, recovery_blocks[i].second);
    AppendRaw(out, rec.data(), rec.size());
  }

  return WriteFile(par_path, out);
}

class WarningObserver : public Par2Observer
{
public:
  void OnWarning(const Par2Warning &warning) override
  {
    warnings.push_back(warning.code);
  }

  bool Has(WarningCode code) const
  {
    return std::find(warnings.begin(), warnings.end(), code) != warnings.end();
  }

  std::vector<WarningCode> warnings;
};

// Bug 1: When renaming a complete copy of a non-recoverable file into place
// fails (for example from a read-only directory), RenameTargetFiles emits
// wcRenameFailed and skips copying the file, leaving the target missing.
// Repair(false) then reports eSuccess and Repair(true) reports eRepairFailed.
bool TestNonRecRenameFailedNotCopied()
{
#ifdef _WIN32
  std::cout << "SKIP nonrec_rename_failed_not_copied: POSIX chmod test\n";
  return true;
#else
  if (geteuid() == 0)
  {
    std::cout << "SKIP nonrec_rename_failed_not_copied: running as root\n";
    return true;
  }

  const bool verify_modes[2] = {false, true};
  bool all_ok = true;

  for (int i = 0; i < 2; ++i)
  {
    const bool verifyafter = verify_modes[i];
    const std::string tag = verifyafter ? "verifyafter=true" : "verifyafter=false";
    TempDir tmp(verifyafter ? "nonrec_ro_v1" : "nonrec_ro_v0");
    if (!tmp.Valid())
    {
      std::cout << "FAIL nonrec_rename_failed_not_copied (" << tag
                << "): failed to create temp dir\n";
      return false;
    }

    const size_t blocksize = 256;
    const Bytes rec_data = MakePattern(blocksize * 2, 11);
    const Bytes other_data = MakePattern(blocksize * 2, 22);
    Bytes other_damaged = other_data;
    other_damaged[0] ^= 0xffu;

    const std::string par_path = tmp.Join("set.par2");
    const std::string rec_path = tmp.Join("rec.bin");
    const std::string other_path = tmp.Join("other.bin");
    const std::string ro_dir = tmp.Join("ro");
    const std::string ro_copy = ro_dir + PATHSEP + "copy.bin";

    std::vector<FileSpec> specs;
    specs.push_back({"rec.bin", rec_data, true, true});
    specs.push_back({"other.bin", other_data, false, false});

    if (!WritePar2Set(par_path, blocksize, specs, {}) ||
        !WriteFile(rec_path, rec_data) ||
        !WriteFile(other_path, other_damaged) ||
        !MakeDirectoryPath(ro_dir) ||
        !WriteFile(ro_copy, other_data))
    {
      std::cout << "FAIL nonrec_rename_failed_not_copied (" << tag
                << "): failed to write fixtures\n";
      return false;
    }

    if (chmod(ro_dir.c_str(), 0555) != 0)
    {
      std::cout << "FAIL nonrec_rename_failed_not_copied (" << tag
                << "): chmod 0555 failed errno=" << errno << "\n";
      return false;
    }
    ModeGuard ro_guard(ro_dir, 0755);

    WarningObserver obs;
    Par2Verifier verifier(tmp.Path());
    verifier.SetObserver(&obs);

    const Result add_res = verifier.AddPar2File(par_path);
    if (add_res != eSuccess)
    {
      std::cout << "FAIL nonrec_rename_failed_not_copied (" << tag
                << "): AddPar2File returned " << ResultName(add_res) << "\n";
      return false;
    }

    const Result ver_res = verifier.Verify({ro_copy});
    if (ver_res != eRepairPossible)
    {
      std::cout << "FAIL nonrec_rename_failed_not_copied (" << tag
                << "): Verify returned " << ResultName(ver_res)
                << ", expected eRepairPossible\n";
      return false;
    }

    const Result rep_res = verifier.Repair(verifyafter);
    const bool exists = FileExists(other_path);
    Bytes actual;
    const bool intact = exists && ReadFile(other_path, actual) && actual == other_data;

    if (rep_res != eSuccess || !exists || !intact)
    {
      std::cout << "FAIL nonrec_rename_failed_not_copied (" << tag
                << "): repair=" << ResultName(rep_res)
                << " other_exists=" << (exists ? "true" : "false")
                << " intact=" << (intact ? "true" : "false")
                << " wcRenameFailed=" << (obs.Has(wcRenameFailed) ? "true" : "false")
                << "\n";
      all_ok = false;
    }
  }

  if (all_ok)
    std::cout << "PASS nonrec_rename_failed_not_copied\n";
  return all_ok;
#endif
}

// Bug 2: LoadPacketsFromOtherFiles searches name + ".*.par2", which:
//   2A: misses the main index file mytest.par2 when started from mytest.vol0+2.par2.
//   2B: misses mixed-case volume files like mytest.vol0+2.Par2 on case-sensitive filesystems.
bool TestLoadOtherFilesMainAndMixedCase()
{
  TempDir tmp("load_other_files");
  if (!tmp.Valid())
  {
    std::cout << "FAIL load_other_files_main_and_mixed_case: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 256;
  const Bytes data = MakePattern(blocksize * 2, 33);
  const Bytes rec0 = MakePattern(blocksize, 41);
  const Bytes rec1 = MakePattern(blocksize, 42);

  const std::string main_path = tmp.Join("mytest.par2");
  const std::string vol_path = tmp.Join("mytest.vol0+2.par2");
  const std::string mixed_vol_path = tmp.Join("mytest.vol0+2.Par2");
  const std::string data_path = tmp.Join("data.bin");

  std::vector<FileSpec> specs;
  specs.push_back({"data.bin", data, true, true});
  std::vector<std::pair<u32, Bytes> > recovery;
  recovery.push_back({0, rec0});
  recovery.push_back({1, rec1});

  if (!WritePar2Split(main_path, vol_path, blocksize, specs, recovery) ||
      !WriteFile(data_path, data))
  {
    std::cout << "FAIL load_other_files_main_and_mixed_case: failed to write fixtures\n";
    return false;
  }

  // 2A: starting from volume file should discover mytest.par2
  bool ok_2a = false;
  Result add_2a = eSuccess;
  {
    Par2Verifier v(tmp.Path());
    add_2a = v.AddPar2File(vol_path, true);
    ok_2a = (add_2a == eSuccess);
  }

  // 2B: starting from main file should discover mixed-case volume mytest.vol0+2.Par2
  bool ok_2b = false;
  u32 rec_count_2b = 0;
  Result ver_2b = eSuccess;
  {
    DiskFile vol_file;
    if (!vol_file.Open(vol_path))
    {
      std::cout << "FAIL load_other_files_main_and_mixed_case: failed to open volume\n";
      return false;
    }
    vol_file.Close();
    if (!vol_file.Rename(mixed_vol_path))
    {
      std::cout << "FAIL load_other_files_main_and_mixed_case: failed to rename volume\n";
      return false;
    }

    Bytes damaged = data;
    damaged[0] ^= 0xffu;
    if (!OverwriteFile(data_path, damaged))
    {
      std::cout << "FAIL load_other_files_main_and_mixed_case: failed to corrupt data.bin\n";
      return false;
    }

    Par2Verifier v(tmp.Path());
    const Result add_2b = v.AddPar2File(main_path, true);
    if (add_2b != eSuccess)
    {
      std::cout << "FAIL load_other_files_main_and_mixed_case: 2B AddPar2File returned "
                << ResultName(add_2b) << "\n";
      return false;
    }

    ver_2b = v.Verify();
    Par2VerifyResult vr;
    if (v.GetVerifyResult(&vr))
      rec_count_2b = vr.recoveryblockcount;
    ok_2b = (rec_count_2b == 2 && ver_2b == eRepairPossible);
  }

  if (ok_2a && ok_2b)
  {
    std::cout << "PASS load_other_files_main_and_mixed_case\n";
    return true;
  }

  std::cout << "FAIL load_other_files_main_and_mixed_case:"
            << " 2A_add_vol=" << ResultName(add_2a) << " (expected eSuccess)"
            << " 2B_rec_count=" << rec_count_2b << " (expected 2)"
            << " 2B_verify=" << ResultName(ver_2b) << " (expected eRepairPossible)\n";
  return false;
}

// Bug 3: Calling AddPar2File on a data file after it was already scanned
// poisons the verifier's state so a subsequent VerifyFile skips re-scanning
// (returning eSuccess) and Verify fails with eFileIOError.
bool TestAddPacketFilePoisonsDataFile()
{
  TempDir tmp("poison_data_file");
  if (!tmp.Valid())
  {
    std::cout << "FAIL add_packet_file_poisons_data_file: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 256;
  const Bytes data = MakePattern(blocksize * 2, 55);
  const Bytes rec0 = MakePattern(blocksize, 56);

  const std::string par_path = tmp.Join("set.par2");
  const std::string data_path = tmp.Join("data.bin");

  std::vector<FileSpec> specs;
  specs.push_back({"data.bin", data, true, true});
  std::vector<std::pair<u32, Bytes> > recovery;
  recovery.push_back({0, rec0});

  if (!WritePar2Set(par_path, blocksize, specs, recovery) ||
      !WriteFile(data_path, data))
  {
    std::cout << "FAIL add_packet_file_poisons_data_file: failed to write fixtures\n";
    return false;
  }

  Par2Verifier v(tmp.Path());
  const Result add_par = v.AddPar2File(par_path);
  if (add_par != eSuccess)
  {
    std::cout << "FAIL add_packet_file_poisons_data_file: AddPar2File(set.par2) returned "
              << ResultName(add_par) << "\n";
    return false;
  }

  const Result first_vf = v.VerifyFile(data_path);
  if (first_vf != eSuccess)
  {
    std::cout << "FAIL add_packet_file_poisons_data_file: initial VerifyFile returned "
              << ResultName(first_vf) << "\n";
    return false;
  }

  v.AddPar2File(data_path, false);

  Bytes damaged = data;
  damaged[0] ^= 0xffu;
  if (!OverwriteFile(data_path, damaged))
  {
    std::cout << "FAIL add_packet_file_poisons_data_file: failed to corrupt data.bin\n";
    return false;
  }

  const Result vf_after = v.VerifyFile(data_path);
  const Result ver_after = v.Verify();

  if (vf_after == eRepairPossible && ver_after == eRepairPossible)
  {
    std::cout << "PASS add_packet_file_poisons_data_file\n";
    return true;
  }

  std::cout << "FAIL add_packet_file_poisons_data_file:"
            << " VerifyFile_after=" << ResultName(vf_after) << " (expected eRepairPossible)"
            << " Verify_after=" << ResultName(ver_after) << " (expected eRepairPossible)\n";
  return false;
}

// Bug 4: ComputeBlockSizeFromCount accepts out-of-bounds block counts
// (blockcount exceeding totalsize/4 units, empty file sizes, and zero count).
bool TestComputeBlockSizeFromCountBounds()
{
  std::string err1, err2, err3;
  u64 bs1 = 999, bs2 = 999, bs3 = 999;

  const bool r1 = ComputeBlockSizeFromCount(&err1, &bs1, 60000, {200000});
  const bool r2 = ComputeBlockSizeFromCount(&err2, &bs2, 1, {0});
  const bool r3 = ComputeBlockSizeFromCount(&err3, &bs3, 0, {});

  if (!r1 && !r2 && !r3)
  {
    std::cout << "PASS compute_blocksize_from_count_bounds\n";
    return true;
  }

  std::cout << "FAIL compute_blocksize_from_count_bounds:"
            << " case1=" << (r1 ? "true" : "false") << "(bs=" << bs1 << ")"
            << " case2=" << (r2 ? "true" : "false") << "(bs=" << bs2 << ")"
            << " case3=" << (r3 ? "true" : "false") << "(bs=" << bs3 << ")\n";
  return false;
}

// Bug 5: FileCheckSummer::Start(startoffset) past EOF returns true with
// bogus BlockLength() == blocksize and ShortBlock() == false due to unsigned
// underflow in filesize - currentoffset.
bool TestFileCheckSummerStartPastEof()
{
  TempDir tmp("fcs_past_eof");
  if (!tmp.Valid())
  {
    std::cout << "FAIL filechecksummer_start_past_eof: failed to create temp dir\n";
    return false;
  }

  const std::string path = tmp.Join("small.bin");
  if (!WriteFile(path, MakePattern(10, 77)))
  {
    std::cout << "FAIL filechecksummer_start_past_eof: failed to write small.bin\n";
    return false;
  }

  DiskFile df;
  if (!df.Open(path))
  {
    std::cout << "FAIL filechecksummer_start_past_eof: failed to open small.bin\n";
    return false;
  }

  u32 wt[256];
  GenerateWindowTable(64, wt);

  FileCheckSummer fcs(&df, 64, wt, Backends(), false);
  const bool started = fcs.Start(20);
  const u64 blk_len = fcs.BlockLength();
  const bool short_blk = fcs.ShortBlock();
  df.Close();

  if (!started || (blk_len == 0 && short_blk))
  {
    std::cout << "PASS filechecksummer_start_past_eof\n";
    return true;
  }

  std::cout << "FAIL filechecksummer_start_past_eof:"
            << " started=" << (started ? "true" : "false")
            << " BlockLength=" << blk_len
            << " ShortBlock=" << (short_blk ? "true" : "false") << "\n";
  return false;
}

// Bug 6: ReedSolomon<Galois16>::Compute overflows u32 outcount * outcount
// when outcount == 65536, allocating a 0-byte rightmatrix and crashing.
bool TestRs16OutcountOverflowSigsegv()
{
#ifdef _WIN32
  std::cout << "SKIP rs16_outcount_overflow_sigsegv: fork guard is POSIX-only\n";
  return true;
#else
  std::cout.flush();
  std::cerr.flush();
  fflush(stdout);
  fflush(stderr);

  const pid_t pid = fork();
  if (pid < 0)
  {
    std::cout << "FAIL rs16_outcount_overflow_sigsegv: fork failed errno=" << errno << "\n";
    return false;
  }

  if (pid == 0)
  {
    ReedSolomon<Galois16> rs;
    rs.SetInput(std::vector<bool>{false});
    rs.SetOutput(true, 0);
    rs.SetOutput(false, 1, 65535);
    rs.Compute(nullptr);
    _exit(0);
  }

  int status = 0;
  pid_t waited = -1;
  do
  {
    waited = waitpid(pid, &status, 0);
  } while (waited < 0 && errno == EINTR);

  if (waited < 0)
  {
    std::cout << "FAIL rs16_outcount_overflow_sigsegv: waitpid failed errno=" << errno << "\n";
    return false;
  }

  if (WIFSIGNALED(status))
  {
    std::cout << "FAIL rs16_outcount_overflow_sigsegv: child crashed with signal "
              << WTERMSIG(status) << "\n";
    return false;
  }

  if (WIFEXITED(status) && WEXITSTATUS(status) == 0)
  {
    std::cout << "PASS rs16_outcount_overflow_sigsegv\n";
    return true;
  }

  std::cout << "FAIL rs16_outcount_overflow_sigsegv: child exited abnormally with status "
            << WEXITSTATUS(status) << "\n";
  return false;
#endif
}

} // namespace

int main()
{
  bool all_ok = true;
  all_ok = TestNonRecRenameFailedNotCopied() && all_ok;
  all_ok = TestLoadOtherFilesMainAndMixedCase() && all_ok;
  all_ok = TestAddPacketFilePoisonsDataFile() && all_ok;
  all_ok = TestComputeBlockSizeFromCountBounds() && all_ok;
  all_ok = TestFileCheckSummerStartPastEof() && all_ok;
  all_ok = TestRs16OutcountOverflowSigsegv() && all_ok;
  return all_ok ? 0 : 1;
}
