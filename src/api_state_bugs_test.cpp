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
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <list>
#include <map>
#include <memory>
#include <new>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#ifdef _WIN32
#include <direct.h>
#include <process.h>
#include <windows.h>
#else
#include <sys/stat.h>
#include <unistd.h>
#endif

#include "libpar2internal.h"

using namespace par2;

namespace
{

typedef std::vector<u8> Bytes;

struct TestOutcome
{
  const char *name;
  bool passed;
  bool skipped;
  std::string detail;
};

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

void AppendLe16(Bytes &out, u16 value)
{
  out.push_back(static_cast<u8>(value & 0xffu));
  out.push_back(static_cast<u8>((value >> 8) & 0xffu));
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
  if (size > 0)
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
    std::memcpy(padded.data(), data, std::min(length, blocksize));
  return padded;
}

Bytes BuildPacket(const PACKETTYPE &type, const MD5Hash &setid, const Bytes &body)
{
  PACKET_HEADER header;
  std::memset(&header, 0, sizeof(header));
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
  if (!body.empty())
    AppendRaw(packet, body.data(), body.size());
  return packet;
}

MD5Hash ComputeFileId(const MD5Hash &hash16k, u64 filesize, const std::string &name)
{
  Bytes id_data;
  AppendRaw(id_data, hash16k.hash, sizeof(hash16k.hash));
  AppendLe64(id_data, filesize);
  AppendRaw(id_data, name.data(), name.size());
  return ComputeMd5(id_data);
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

Bytes BuildUnicodeFilenamePacketUtf16(const MD5Hash &setid,
                                      const MD5Hash &fileid,
                                      const std::vector<u16> &utf16_name)
{
  Bytes body;
  AppendRaw(body, fileid.hash, sizeof(fileid.hash));
  for (size_t i = 0; i < utf16_name.size(); ++i)
    AppendLe16(body, utf16_name[i]);
  AppendPad4(body, utf16_name.size() * 2);

  return BuildPacket(unicodefilenamepacket_type, setid, body);
}

Bytes Concat(const Bytes &a, const Bytes &b)
{
  Bytes out;
  out.reserve(a.size() + b.size());
  out.insert(out.end(), a.begin(), a.end());
  out.insert(out.end(), b.begin(), b.end());
  return out;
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

bool DeleteFilePath(const std::string &path)
{
  DiskFile file;
  if (!file.Open(path))
    return false;
  file.Close();
  return file.Delete();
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

void RemoveDirectoryRecursive(const std::string &path)
{
  std::unique_ptr<std::list<std::string> > dirs = DiskFile::FindDirectories(path);
  if (dirs)
  {
    for (std::list<std::string>::const_iterator it = dirs->begin();
         it != dirs->end();
         ++it)
    {
      RemoveDirectoryRecursive(*it);
    }
  }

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

  RemoveDirectoryPath(path);
}

bool MakeHardLink(const std::string &existing, const std::string &linkname)
{
#ifdef _WIN32
  std::wstring wexisting;
  std::wstring wlink;
  if (!utf8::Utf8ToWide(existing, wexisting) || !utf8::Utf8ToWide(linkname, wlink))
    return false;
  return ::CreateHardLinkW(wlink.c_str(), wexisting.c_str(), nullptr) != 0;
#else
  return ::link(existing.c_str(), linkname.c_str()) == 0;
#endif
}

class TempDir
{
public:
  explicit TempDir(const std::string &label)
  {
#ifdef _WIN32
    static std::atomic<unsigned> counter(0);
    const std::string base = DiskFile::GetCanonicalPathname(".");
    path_ = base + PATHSEP + "par2_api_state_bugs_" + label + "_" +
            std::to_string(_getpid()) + "_" + std::to_string(++counter);
    std::wstring wpath;
    if (utf8::Utf8ToWide(path_, wpath) && _wmkdir(wpath.c_str()) == 0)
      valid_ = true;
#else
    std::string tmpl = "/tmp/par2_api_state_bugs_" + label + "_XXXXXX";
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
      RemoveDirectoryRecursive(path_);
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

// Bug 1: Par2Creator with scVariable, recoveryblockcount=5 and
// recoveryfilecount=5 generates duplicate filename set.vol5+0.par2 and fails
// with eFileIOError ("File exists") instead of either succeeding with valid
// distinct files or rejecting the parameters with eInvalidCommandLineArguments.
TestOutcome TestScVariableDuplicateVolFilename()
{
  const char *name = "scvariable_duplicate_vol_filename";
  TempDir dir("scvar");
  if (!dir.Valid())
    return {name, false, false, "failed to create temp dir"};

  const std::string src_path = dir.Join("data.bin");
  const Bytes data = MakePattern(2048, 11);
  if (!WriteFile(src_path, data))
    return {name, false, false, "failed to write source file"};

  const std::string par_path = dir.Join("set.par2");

  Par2Creator creator(dir.Path());
  creator.SetSourceFiles({src_path});
  creator.SetBlockSize(512);
  creator.SetRecoveryBlockCount(5);
  creator.SetRecoveryFileScheme(scVariable, 5);
  creator.SetThreadCounts(1, 1);

  const Result res = creator.Create(par_path);
  Par2Error err;
  const bool has_err = creator.GetLastError(&err);

  if (res == eInvalidCommandLineArguments)
    return {name, true, false, "rejected with eInvalidCommandLineArguments"};

  if (res == eSuccess)
  {
    Par2Verifier verifier(dir.Path());
    verifier.SetThreadCounts(1, 1);
    const Result add_res = verifier.AddPar2File(par_path, true);
    Par2SetInfo info;
    if (add_res != eSuccess || !verifier.GetSetInfo(&info) || info.recoveryblockcount != 5)
    {
      std::ostringstream oss;
      oss << "Create succeeded but set verification failed: add=" << ResultName(add_res)
          << " recoveryblockcount=" << info.recoveryblockcount;
      return {name, false, false, oss.str()};
    }
    return {name, true, false, "created valid distinct set with 5 recovery blocks"};
  }

  std::ostringstream oss;
  oss << "Create returned " << ResultName(res);
  if (has_err)
    oss << " (code=" << err.code << ", msg=\"" << err.message << "\")";
  return {name, false, false, oss.str()};
}

// Bug 2: Adding a UnicodeFilenamePacket in a second PAR2 file after Verify()
// does not change sourceblockcount or file counts, so Restart() never runs and
// Repair() does not rename the intact ASCII file to the Unicode name.
TestOutcome TestAddPar2UnicodeNoRestart()
{
  const char *name = "add_par2_unicode_no_restart";
  TempDir dir("unicode");
  if (!dir.Valid())
    return {name, false, false, "failed to create temp dir"};

  const std::string ascii_name = "ascii.bin";
  // UTF-8 encoding of "caf<U+00E9>.bin".
  const std::string unicode_name = "caf\xc3\xa9.bin";
  const std::vector<u16> unicode_utf16 = {'c', 'a', 'f', 0x00e9u, '.', 'b', 'i', 'n'};
  const Bytes data = MakePattern(1024, 23);

  const std::string ascii_path = dir.Join(ascii_name);
  const std::string unicode_path = dir.Join(unicode_name);
  if (!WriteFile(ascii_path, data))
    return {name, false, false, "failed to write ascii.bin"};

  const u64 blocksize = 1024;
  const size_t len16k = std::min<size_t>(data.size(), 16384);
  const MD5Hash hash16k = ComputeMd5(data.data(), len16k);
  const MD5Hash fileid = ComputeFileId(hash16k, static_cast<u64>(data.size()), ascii_name);

  MD5Hash setid;
  const Bytes main_pkt = BuildMainPacket(blocksize, 1, {fileid}, &setid);
  const Bytes desc_pkt = BuildDescriptionPacket(setid, ascii_name, data, nullptr);
  const Bytes ifsc_pkt = BuildVerificationPacket(setid, fileid, data, static_cast<size_t>(blocksize));
  const Bytes uni_pkt = BuildUnicodeFilenamePacketUtf16(setid, fileid, unicode_utf16);

  const std::string p1_path = dir.Join("p1.par2");
  const std::string p2_path = dir.Join("p2.par2");
  if (!WriteFile(p1_path, Concat(Concat(main_pkt, desc_pkt), ifsc_pkt)) ||
      !WriteFile(p2_path, uni_pkt))
  {
    return {name, false, false, "failed to write PAR2 files"};
  }

  Par2Verifier verifier(dir.Path());
  verifier.SetThreadCounts(1, 1);

  const Result r_add1 = verifier.AddPar2File(p1_path, false);
  if (r_add1 != eSuccess)
    return {name, false, false, std::string("AddPar2File(p1) failed: ") + ResultName(r_add1)};

  const Result r_verify = verifier.Verify();
  if (r_verify != eSuccess)
    return {name, false, false, std::string("Verify() failed: ") + ResultName(r_verify)};

  const Result r_add2 = verifier.AddPar2File(p2_path, false);
  if (r_add2 != eSuccess)
    return {name, false, false, std::string("AddPar2File(p2) failed: ") + ResultName(r_add2)};

  const Result r_repair = verifier.Repair();
  if (r_repair != eSuccess)
    return {name, false, false, std::string("Repair() failed: ") + ResultName(r_repair)};

  if (!DiskFile::FileExists(unicode_path))
  {
    Par2VerifyResult vr;
    verifier.GetVerifyResult(&vr);
    std::ostringstream oss;
    oss << "unicode target file was not created on disk (completefilecount="
        << vr.completefilecount << ", renamedfilecount=" << vr.renamedfilecount
        << ", ascii_still_exists=" << (DiskFile::FileExists(ascii_path) ? "true" : "false") << ")";
    return {name, false, false, oss.str()};
  }

  return {name, true, false, "renamed ascii.bin to unicode target"};
}

// Bug 3: Re-adding a previously seen file with volumes=false while another
// file is in cutpar2files bypasses the early return in DoAddPar2File and
// unconditionally latches known->second = true, so a later AddPar2File(set, true)
// skips loading its volume files.
TestOutcome TestAddPar2KnownVolumesLatch()
{
  const char *name = "add_par2_known_volumes_latch";
  TempDir dir("latch");
  if (!dir.Valid())
    return {name, false, false, "failed to create temp dir"};

  const std::string src_path = dir.Join("f.bin");
  const Bytes data = MakePattern(1024, 37);
  if (!WriteFile(src_path, data))
    return {name, false, false, "failed to write f.bin"};

  const std::string set_par = dir.Join("set.par2");
  {
    Par2Creator creator(dir.Path());
    creator.SetSourceFiles({src_path});
    creator.SetBlockSize(1024);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    creator.SetThreadCounts(1, 1);
    const Result cr = creator.Create(set_par);
    if (cr != eSuccess)
      return {name, false, false, std::string("Par2Creator failed: ") + ResultName(cr)};
  }

  const std::string vol_par = dir.Join("set.vol0+1.par2");
  if (!DiskFile::FileExists(vol_par))
    return {name, false, false, "expected set.vol0+1.par2 was not created"};

  // Build an unrelated PAR2 file so cancelling while loading it inserts it
  // into cutpar2files without affecting the main set's packets.
  const Bytes other_data = MakePattern(512, 91);
  const std::string other_name = "other.bin";
  const MD5Hash other_hash16k = ComputeMd5(other_data);
  const MD5Hash other_fileid = ComputeFileId(other_hash16k, static_cast<u64>(other_data.size()), other_name);
  MD5Hash other_setid;
  const Bytes other_main = BuildMainPacket(512, 1, {other_fileid}, &other_setid);
  const Bytes other_desc = BuildDescriptionPacket(other_setid, other_name, other_data, nullptr);
  const std::string other_par = dir.Join("other.par2");
  if (!WriteFile(other_par, Concat(other_main, other_desc)))
    return {name, false, false, "failed to write other.par2"};

  Par2Verifier verifier(dir.Path());
  verifier.SetThreadCounts(1, 1);

  const Result r1 = verifier.AddPar2File(set_par, false);
  if (r1 != eSuccess)
    return {name, false, false, std::string("AddPar2File(set, false) #1 failed: ") + ResultName(r1)};

  verifier.Cancel();
  const Result r2 = verifier.AddPar2File(other_par, false);
  verifier.ClearCancel();
  if (r2 != eCancelled)
    return {name, false, false, std::string("AddPar2File(other, false) expected eCancelled, got ") + ResultName(r2)};

  const Result r3 = verifier.AddPar2File(set_par, false);
  if (r3 != eSuccess)
    return {name, false, false, std::string("AddPar2File(set, false) #2 failed: ") + ResultName(r3)};

  const Result r4 = verifier.AddPar2File(other_par, false);
  if (r4 != eSuccess)
    return {name, false, false, std::string("AddPar2File(other, false) #2 failed: ") + ResultName(r4)};

  const Result r5 = verifier.AddPar2File(set_par, true);
  if (r5 != eSuccess)
    return {name, false, false, std::string("AddPar2File(set, true) failed: ") + ResultName(r5)};

  Par2SetInfo info;
  if (!verifier.GetSetInfo(&info))
    return {name, false, false, "GetSetInfo returned false"};

  if (info.recoveryblockcount != 1)
  {
    std::ostringstream oss;
    oss << "expected recoveryblockcount=1, got " << info.recoveryblockcount;
    return {name, false, false, oss.str()};
  }

  return {name, true, false, "loaded volume recovery block"};
}

// Bug 4: When a missing file is supplied as an intact extra copy outside
// basepath, Repair(false) copies it into basepath without reading it back,
// yet state->readback is set true because damagedfilecount + missingfilecount == 0.
// GetFoundBlocks then returns true with all-false entries instead of false.
TestOutcome TestRepairOutsideCopyReadbackFlag()
{
  const char *name = "repair_outside_copy_readback_flag";
  TempDir base("base");
  TempDir outside("outside");
  if (!base.Valid() || !outside.Valid())
    return {name, false, false, "failed to create temp dirs"};

  const std::string target_path = base.Join("f.bin");
  const Bytes data = MakePattern(2048, 41);
  if (!WriteFile(target_path, data))
    return {name, false, false, "failed to write f.bin"};

  const std::string par_path = base.Join("set.par2");
  {
    Par2Creator creator(base.Path());
    creator.SetSourceFiles({target_path});
    creator.SetBlockSize(1024);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    creator.SetThreadCounts(1, 1);
    const Result cr = creator.Create(par_path);
    if (cr != eSuccess)
      return {name, false, false, std::string("Par2Creator failed: ") + ResultName(cr)};
  }

  if (!DeleteFilePath(target_path))
    return {name, false, false, "failed to remove base/f.bin"};

  const std::string outside_copy = outside.Join("copy.bin");
  if (!WriteFile(outside_copy, data))
    return {name, false, false, "failed to write outside/copy.bin"};

  Par2Verifier verifier(base.Path());
  verifier.SetThreadCounts(1, 1);

  const Result r_add = verifier.AddPar2File(par_path, true);
  if (r_add != eSuccess)
    return {name, false, false, std::string("AddPar2File failed: ") + ResultName(r_add)};

  const Result r_verify = verifier.Verify({outside_copy});
  if (r_verify != eRepairPossible)
    return {name, false, false, std::string("Verify expected eRepairPossible, got ") + ResultName(r_verify)};

  const Result r_repair = verifier.Repair(false);
  if (r_repair != eSuccess)
    return {name, false, false, std::string("Repair(false) failed: ") + ResultName(r_repair)};

  if (!DiskFile::FileExists(target_path))
    return {name, false, false, "repaired base/f.bin does not exist"};

  std::vector<bool> blocks;
  if (verifier.GetFoundBlocks("f.bin", &blocks))
  {
    std::ostringstream oss;
    oss << "GetFoundBlocks unexpectedly returned true with {";
    for (size_t i = 0; i < blocks.size(); ++i)
    {
      if (i > 0)
        oss << ", ";
      oss << (blocks[i] ? "true" : "false");
    }
    oss << "}";
    return {name, false, false, oss.str()};
  }

  return {name, true, false, "GetFoundBlocks returned false after unverified outside copy"};
}

// Bug 5: When Repair() returns eRepairNotPossible after in-place repair is
// refused (e.g. hardlink), DoRepair restores state->damagedranges but already
// called impl->ForgetDamagedRanges(), leaving GetVerifyResult out of sync with
// GetDamagedRanges.
TestOutcome TestDoRepairDamagedRangesDesync()
{
  const char *name = "do_repair_damagedranges_desync";
  TempDir dir("drdesync");
  if (!dir.Valid())
    return {name, false, false, "failed to create temp dir"};

  const std::string target_path = dir.Join("f.bin");
  Bytes data = MakePattern(4096, 53);
  if (!WriteFile(target_path, data))
    return {name, false, false, "failed to write f.bin"};

  const std::string par_path = dir.Join("set.par2");
  {
    Par2Creator creator(dir.Path());
    creator.SetSourceFiles({target_path});
    creator.SetBlockSize(1024);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    creator.SetThreadCounts(1, 1);
    const Result cr = creator.Create(par_path);
    if (cr != eSuccess)
      return {name, false, false, std::string("Par2Creator failed: ") + ResultName(cr)};
  }

  // Corrupt disjoint intra-block offsets: block 0 offset 0, block 1 offset 512.
  data[0] ^= 0xffu;
  data[1] ^= 0xffu;
  data[1536] ^= 0xffu;
  data[1537] ^= 0xffu;
  if (!DeleteFilePath(target_path) || !WriteFile(target_path, data))
    return {name, false, false, "failed to rewrite damaged f.bin"};

  const std::string link_path = dir.Join("f.bin.link");
  if (!MakeHardLink(target_path, link_path))
  {
#ifdef _WIN32
    return {name, false, true, "skipped on Windows because hardlink creation failed"};
#else
    return {name, false, false, "failed to create hardlink"};
#endif
  }

  Par2Verifier verifier(dir.Path());
  verifier.SetThreadCounts(1, 1);
  verifier.SetInPlaceRepair(true);
  if (!verifier.SetDamagedRanges("f.bin", {{0, 2}, {1536, 2}}))
    return {name, false, false, "SetDamagedRanges returned false"};

  const Result r_add = verifier.AddPar2File(par_path, true);
  if (r_add != eSuccess)
    return {name, false, false, std::string("AddPar2File failed: ") + ResultName(r_add)};

  const Result r_verify = verifier.Verify();
  if (r_verify != eRepairPossible)
    return {name, false, false, std::string("Verify expected eRepairPossible, got ") + ResultName(r_verify)};

  Par2VerifyResult before;
  if (!verifier.GetVerifyResult(&before) || before.recoveryblocksneeded != 1)
  {
    std::ostringstream oss;
    oss << "expected needed_before=1, got " << before.recoveryblocksneeded;
    return {name, false, false, oss.str()};
  }

  const Result r_repair = verifier.Repair();
  if (r_repair != eRepairNotPossible)
    return {name, false, false, std::string("Repair expected eRepairNotPossible, got ") + ResultName(r_repair)};

  const std::map<std::string, std::vector<Par2ByteRange> > retained = verifier.GetDamagedRanges();
  Par2VerifyResult after;
  if (!verifier.GetVerifyResult(&after))
    return {name, false, false, "GetVerifyResult failed after Repair"};

  if (retained.size() != 1 || after.recoveryblocksneeded != before.recoveryblocksneeded)
  {
    std::ostringstream oss;
    oss << "needed_after=" << after.recoveryblocksneeded
        << " (needed_before=" << before.recoveryblocksneeded
        << "), GetDamagedRanges().size()=" << retained.size();
    return {name, false, false, oss.str()};
  }

  return {name, true, false, "recoveryblocksneeded stayed in sync with retained damaged ranges"};
}

class ArmingObserver : public Par2Observer
{
public:
  explicit ArmingObserver(std::atomic<bool> &arm) : arm_(arm) {}

  void OnSetInfo(const Par2SetInfo &) override
  {
    arm_.store(true, std::memory_order_release);
  }

private:
  std::atomic<bool> &arm_;
};

// Bug 6: If impl->Add throws std::bad_alloc inside Par2Verifier::Restart(),
// state->restarting remains true and impl's observer stays nullptr. Later
// Cancel() calls stop forwarding to impl.
TestOutcome TestRestartBadAllocBreaksCancelAndObserver()
{
  const char *name = "restart_bad_alloc_breaks_cancel_and_observer";
  TempDir dir("restartoom");
  if (!dir.Valid())
    return {name, false, false, "failed to create temp dir"};

  const std::string src_path = dir.Join("f.bin");
  const Bytes data = MakePattern(1024, 67);
  if (!WriteFile(src_path, data))
    return {name, false, false, "failed to write f.bin"};

  const std::string set_par = dir.Join("set.par2");
  {
    Par2Creator creator(dir.Path());
    creator.SetSourceFiles({src_path});
    creator.SetBlockSize(1024);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    creator.SetThreadCounts(1, 1);
    const Result cr = creator.Create(set_par);
    if (cr != eSuccess)
      return {name, false, false, std::string("Par2Creator failed: ") + ResultName(cr)};
  }

  const std::string vol_par = dir.Join("set.vol0+1.par2");
  if (!DiskFile::FileExists(vol_par))
    return {name, false, false, "expected set.vol0+1.par2 was not created"};

  std::atomic<bool> arm_throw(false);
  std::atomic<bool> threw(false);

  Backends backends;
  backends.md5stream = [&arm_throw, &threw]() -> std::unique_ptr<MD5Stream> {
    if (arm_throw.load(std::memory_order_acquire))
    {
      bool expected = false;
      if (threw.compare_exchange_strong(expected, true, std::memory_order_acq_rel))
        throw std::bad_alloc();
    }
    return nullptr;
  };

  ArmingObserver observer(arm_throw);
  Par2Verifier verifier(dir.Path(), backends);
  verifier.SetThreadCounts(1, 1);
  verifier.SetObserver(&observer);

  const Result r_scan = verifier.VerifyFile(src_path);
  if (r_scan != eInsufficientCriticalData)
    return {name, false, false, std::string("VerifyFile expected eInsufficientCriticalData, got ") + ResultName(r_scan)};

  const Result r_add = verifier.AddPar2File(set_par, false);
  if (r_add != eMemoryError || !threw.load(std::memory_order_acquire))
  {
    std::ostringstream oss;
    oss << "AddPar2File(set.par2) expected eMemoryError with throw, got "
        << ResultName(r_add) << " (threw=" << (threw.load() ? "true" : "false") << ")";
    return {name, false, false, oss.str()};
  }

  verifier.Cancel();
  const Result r_after = verifier.AddPar2File(vol_par, false);
  if (r_after != eCancelled)
  {
    std::ostringstream oss;
    oss << "AddPar2File after Cancel() expected eCancelled, got " << ResultName(r_after);
    return {name, false, false, oss.str()};
  }

  return {name, true, false, "Cancel() continued forwarding after bad_alloc in Restart()"};
}

} // namespace

int main()
{
  typedef TestOutcome (*TestFn)();
  const TestFn tests[] = {
    TestScVariableDuplicateVolFilename,
    TestAddPar2UnicodeNoRestart,
    TestAddPar2KnownVolumesLatch,
    TestRepairOutsideCopyReadbackFlag,
    TestDoRepairDamagedRangesDesync,
    TestRestartBadAllocBreaksCancelAndObserver,
  };

  int failures = 0;
  int skipped = 0;
  for (size_t i = 0; i < sizeof(tests) / sizeof(tests[0]); ++i)
  {
    const TestOutcome out = tests[i]();
    if (out.skipped)
    {
      ++skipped;
      std::cout << "SKIP " << out.name << ": " << out.detail << "\n";
    }
    else if (out.passed)
    {
      std::cout << "PASS " << out.name << ": " << out.detail << "\n";
    }
    else
    {
      ++failures;
      std::cout << "FAIL " << out.name << ": " << out.detail << "\n";
    }
  }

  std::cout << "Summary: "
            << (sizeof(tests) / sizeof(tests[0]) - failures - skipped) << " passed, "
            << failures << " failed, "
            << skipped << " skipped\n";

  return failures > 0 ? 1 : 0;
}
