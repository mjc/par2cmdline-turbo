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
#include <sys/stat.h>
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

Bytes BuildUnicodeFilenamePacket(const MD5Hash &setid,
                                 const MD5Hash &fileid,
                                 const std::string &ascii_name)
{
  Bytes body;
  AppendRaw(body, fileid.hash, sizeof(fileid.hash));
  for (size_t i = 0; i < ascii_name.size(); ++i)
  {
    body.push_back(static_cast<u8>(ascii_name[i]));
    body.push_back(0);
  }
  AppendPad4(body, ascii_name.size() * 2);

  return BuildPacket(unicodefilenamepacket_type, setid, body);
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

class TempDir
{
public:
  explicit TempDir(const std::string &label)
  {
#ifdef _WIN32
    static unsigned counter = 0;
    const std::string base = DiskFile::GetCanonicalPathname(".");
    path_ = base + PATHSEP + "par2_repair_bugs_" + label + "_" +
            std::to_string(_getpid()) + "_" + std::to_string(++counter);
    std::wstring wpath;
    if (utf8::Utf8ToWide(path_, wpath) && _wmkdir(wpath.c_str()) == 0)
      valid_ = true;
#else
    std::string tmpl = "/tmp/par2_repair_bugs_" + label + "_XXXXXX";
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
    if (!valid_)
      return;

    std::unique_ptr<std::list<std::string> > files =
        DiskFile::FindFiles(path_, "*", false, false);
    if (files)
    {
      for (std::list<std::string>::const_iterator it = files->begin();
           it != files->end();
           ++it)
      {
        DeleteFilePath(*it);
      }
    }
    RemoveDirectoryPath(path_);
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

// Patch 4 bytes of data starting at patch_offset so that
// ComputeBlockCrc(PadBlock(data, data.size(), blocksize)) == target_crc.
bool PatchShortBlockCrc32(Bytes &data,
                          size_t blocksize,
                          size_t patch_offset,
                          u32 target_crc)
{
  if (patch_offset + 4 > data.size() || data.size() > blocksize)
    return false;

  const Bytes base_padded = PadBlock(data.data(), data.size(), blocksize);
  const u32 base_crc = ComputeBlockCrc(base_padded);
  const u32 diff_target = target_crc ^ base_crc;

  u32 basis[32];
  for (int i = 0; i < 32; ++i)
  {
    Bytes tmp = base_padded;
    tmp[patch_offset + static_cast<size_t>(i / 8)] ^= static_cast<u8>(1u << (i % 8));
    basis[i] = ComputeBlockCrc(tmp) ^ base_crc;
  }

  u32 pivot_vec[32];
  u32 pivot_mask[32];
  memset(pivot_vec, 0, sizeof(pivot_vec));
  memset(pivot_mask, 0, sizeof(pivot_mask));

  for (int i = 0; i < 32; ++i)
  {
    u32 v = basis[i];
    u32 m = 1u << i;
    for (int b = 31; b >= 0; --b)
    {
      if ((v & (1u << b)) == 0)
        continue;
      if (pivot_vec[b] == 0)
      {
        pivot_vec[b] = v;
        pivot_mask[b] = m;
        break;
      }
      v ^= pivot_vec[b];
      m ^= pivot_mask[b];
    }
  }

  u32 solve_mask = 0;
  u32 rem = diff_target;
  for (int b = 31; b >= 0; --b)
  {
    if ((rem & (1u << b)) != 0)
    {
      if (pivot_vec[b] == 0)
        return false;
      rem ^= pivot_vec[b];
      solve_mask ^= pivot_mask[b];
    }
  }

  for (int i = 0; i < 32; ++i)
  {
    if ((solve_mask & (1u << i)) != 0)
      data[patch_offset + static_cast<size_t>(i / 8)] ^= static_cast<u8>(1u << (i % 8));
  }

  const Bytes check_padded = PadBlock(data.data(), data.size(), blocksize);
  return ComputeBlockCrc(check_padded) == target_crc;
}

struct FileSpec
{
  std::string desc_name;
  std::string unicode_name;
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

  // Compute file IDs first (using a placeholder setid) to build the MainPacket.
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

    if (!specs[i].unicode_name.empty())
    {
      const Bytes uni = BuildUnicodeFilenamePacket(setid, fid, specs[i].unicode_name);
      stream.insert(stream.end(), uni.begin(), uni.end());
    }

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

// Bug 1: MainPacket::Load accepts overflowing blocksize values
// (0x8000000000000000ULL and 0x8000000000000004ULL).
// Note: end-to-end Par2Verifier::Verify() is intentionally not invoked here
// because it triggers a UBSan null-ptr offset at bufferpool.h:70 and an ASan
// heap-buffer-overflow; calling MainPacket::Load directly avoids aborting the
// remaining tests.
bool TestMainPacketOverflowBlocksize()
{
  TempDir tmp("mainpacket_overflow");
  if (!tmp.Valid())
  {
    std::cout << "FAIL mainpacket_overflow_blocksize: failed to create temp dir\n";
    return false;
  }

  const u64 bad_blocksizes[] = {
    0x8000000000000000ULL,
    0x8000000000000004ULL
  };

  bool ok = true;
  for (size_t i = 0; i < 2; ++i)
  {
    const u64 bs = bad_blocksizes[i];
    MD5Hash setid = {};
    const std::vector<MD5Hash> no_files;
    const Bytes pkt = BuildMainPacket(bs, 0, no_files, &setid);
    const std::string path = tmp.Join("bad_" + std::to_string(i) + ".par2");

    if (!WriteFile(path, pkt))
    {
      std::cout << "FAIL mainpacket_overflow_blocksize: failed to write packet " << i << "\n";
      return false;
    }

    DiskFile file;
    PACKET_HEADER header;
    memset(&header, 0, sizeof(header));
    if (!file.Open(path) || !file.Read(0, &header, sizeof(header)))
    {
      std::cout << "FAIL mainpacket_overflow_blocksize: failed to read packet header " << i << "\n";
      return false;
    }

    MainPacket mp;
    const bool loaded = mp.Load(&file, 0, header);
    file.Close();

    if (loaded)
    {
      std::cout << "FAIL mainpacket_overflow_blocksize: MainPacket::Load accepted blocksize 0x"
                << std::hex << bs << std::dec << "\n";
      ok = false;
    }
  }

  if (ok)
    std::cout << "PASS mainpacket_overflow_blocksize\n";
  return ok;
}

// Bug 2: VerificationHashTable::FindMatch reuses ShortHash(length) for the
// full-block hash table lookup when a short suggested block has a CRC32
// collision with the short prefix of the next full block.
bool TestFindMatchShortHashCollision()
{
  TempDir tmp("short_hash_collision");
  if (!tmp.Valid())
  {
    std::cout << "FAIL findmatch_short_hash_collision: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 64;
  const Bytes a0 = MakePattern(blocksize, 10);
  Bytes a1 = MakePattern(16, 20);
  const Bytes b0 = MakePattern(blocksize, 30);

  const Bytes b0_short_padded = PadBlock(b0.data(), 16, blocksize);
  const u32 target_crc = ComputeBlockCrc(b0_short_padded);
  if (!PatchShortBlockCrc32(a1, blocksize, 12, target_crc))
  {
    std::cout << "FAIL findmatch_short_hash_collision: GF(2) CRC32 patch failed\n";
    return false;
  }

  const Bytes a1_padded = PadBlock(a1.data(), a1.size(), blocksize);
  if (ComputeBlockCrc(a1_padded) != target_crc ||
      ComputeMd5(a1_padded) == ComputeMd5(b0_short_padded))
  {
    std::cout << "FAIL findmatch_short_hash_collision: collision invariant failed\n";
    return false;
  }

  const Bytes file_a = Concat(a0, a1);
  const Bytes combined = Concat(a0, b0);

  const std::string par_path = tmp.Join("set.par2");
  const std::string combined_path = tmp.Join("combined");

  std::vector<FileSpec> specs;
  specs.push_back({"file_a", "", file_a, true, true});
  specs.push_back({"file_b", "", b0, true, true});

  if (!WritePar2Set(par_path, blocksize, specs, {}) || !WriteFile(combined_path, combined))
  {
    std::cout << "FAIL findmatch_short_hash_collision: failed to write fixtures\n";
    return false;
  }

  Par2Verifier verifier(tmp.Path());
  if (verifier.AddPar2File(par_path) != eSuccess)
  {
    std::cout << "FAIL findmatch_short_hash_collision: AddPar2File failed\n";
    return false;
  }

  verifier.Verify({combined_path});

  Par2VerifyResult vr;
  if (!verifier.GetVerifyResult(&vr))
  {
    std::cout << "FAIL findmatch_short_hash_collision: GetVerifyResult failed\n";
    return false;
  }

  if (vr.availableblockcount == 2 && vr.missingblockcount == 1)
  {
    std::cout << "PASS findmatch_short_hash_collision\n";
    return true;
  }

  std::cout << "FAIL findmatch_short_hash_collision: expected avail=2 missing=1, got avail="
            << vr.availableblockcount << " missing=" << vr.missingblockcount << "\n";
  return false;
}

// Bug 3: VerificationHashTable::FindMatch lets a damaged extra file steal an
// already-found FirstBlock() from its target file when matched at offset 0.
bool TestFindMatchExtraStealsFirstBlock()
{
  TempDir tmp("extra_steals_first_block");
  if (!tmp.Valid())
  {
    std::cout << "FAIL findmatch_extra_steals_first_block: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 64;
  const Bytes a0 = MakePattern(blocksize, 41);
  const Bytes a1 = MakePattern(blocksize, 42);
  const Bytes b0 = MakePattern(blocksize, 43);
  const Bytes garbage1 = MakePattern(blocksize, 44);
  const Bytes garbage2 = MakePattern(blocksize, 45);
  const Bytes rec0 = MakePattern(blocksize, 46);

  const Bytes file_a_orig = Concat(a0, a1);
  const Bytes file_a_damaged = Concat(a0, garbage1);
  const Bytes extra_data = Concat(a0, garbage2);

  const std::string par_path = tmp.Join("set.par2");
  const std::string a_path = tmp.Join("file_a");
  const std::string extra_path = tmp.Join("extra");

  std::vector<FileSpec> specs;
  specs.push_back({"file_a", "", file_a_orig, true, true});
  specs.push_back({"file_b", "", b0, true, true});

  std::vector<std::pair<u32, Bytes> > recs;
  recs.push_back({0u, rec0});

  if (!WritePar2Set(par_path, blocksize, specs, recs) ||
      !WriteFile(a_path, file_a_damaged) ||
      !WriteFile(extra_path, extra_data))
  {
    std::cout << "FAIL findmatch_extra_steals_first_block: failed to write fixtures\n";
    return false;
  }

  Par2Verifier verifier(tmp.Path());
  if (verifier.AddPar2File(par_path) != eSuccess)
  {
    std::cout << "FAIL findmatch_extra_steals_first_block: AddPar2File failed\n";
    return false;
  }

  verifier.SetInPlaceRepair(true);
  verifier.Verify({extra_path});

  std::vector<bool> found;
  const bool got = verifier.GetFoundBlocks("file_a", &found);
  const std::vector<bool> expected = {true, false};
  if (got && found == expected)
  {
    std::cout << "PASS findmatch_extra_steals_first_block\n";
    return true;
  }

  std::cout << "FAIL findmatch_extra_steals_first_block: got=" << (got ? "true" : "false")
            << " found={";
  for (size_t i = 0; i < found.size(); ++i)
    std::cout << (i > 0 ? ", " : "") << (found[i] ? "true" : "false");
  std::cout << "}, expected={true, false}\n";
  return false;
}

// Bug 4: RenameTargetFiles othernamedfiles loop renames a damaged
// non-recoverable file into backuplist when a missing recoverable file shares
// its description filename via a unicode filename override and reuses one of
// its blocks.
bool TestRenameTargetFilesNonRecoverableBackup()
{
  TempDir tmp("rename_nonrec_backup");
  if (!tmp.Valid())
  {
    std::cout << "FAIL rename_target_files_nonrec_backup: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 64;
  const Bytes a0 = MakePattern(blocksize, 51);
  const Bytes b0 = MakePattern(blocksize, 52);
  const Bytes bad = MakePattern(blocksize, 53);

  const Bytes file_b_orig = Concat(b0, a0);
  const Bytes file_b_damaged = Concat(bad, a0);

  const std::string par_path = tmp.Join("set.par2");
  const std::string b_path = tmp.Join("B_nonrec");

  std::vector<FileSpec> specs;
  // Recoverable A: unicode name "A_uni", description name "B_nonrec", [A0].
  specs.push_back({"B_nonrec", "A_uni", a0, true, true});
  // Non-recoverable B: description name "B_nonrec", [B0, A0], no IFSC packet.
  specs.push_back({"B_nonrec", "", file_b_orig, false, false});

  // For a single recoverable block A0, RS coefficient for exponent 0 is 1.
  std::vector<std::pair<u32, Bytes> > recs;
  recs.push_back({0u, a0});

  if (!WritePar2Set(par_path, blocksize, specs, recs) ||
      !WriteFile(b_path, file_b_damaged))
  {
    std::cout << "FAIL rename_target_files_nonrec_backup: failed to write fixtures\n";
    return false;
  }

  Par2Verifier verifier(tmp.Path());
  if (verifier.AddPar2File(par_path) != eSuccess)
  {
    std::cout << "FAIL rename_target_files_nonrec_backup: AddPar2File failed\n";
    return false;
  }

  verifier.Verify();
  verifier.Repair();

  const std::vector<std::string> backups = verifier.GetBackupFiles();
  const bool b_exists = DiskFile::FileExists(b_path);
  if (backups.empty() && b_exists)
  {
    std::cout << "PASS rename_target_files_nonrec_backup\n";
    return true;
  }

  std::cout << "FAIL rename_target_files_nonrec_backup: backup_count=" << backups.size()
            << " B_nonrec_exists=" << (b_exists ? "true" : "false") << "\n";
  return false;
}

// Bug 5: VerificationHashTable::FindMatch mispairs renamed files that share an
// identical block 0 in rename-only mode.
bool TestFindMatchMispairsRenamedFiles()
{
  TempDir tmp("mispair_renamed");
  if (!tmp.Valid())
  {
    std::cout << "FAIL findmatch_mispairs_renamed: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 64;
  const Bytes x = MakePattern(blocksize, 61);
  const Bytes y = MakePattern(blocksize, 62);
  const Bytes z = MakePattern(blocksize, 63);

  const Bytes file_a = Concat(x, y);
  const Bytes file_b = Concat(x, z);

  const std::string par_path = tmp.Join("set.par2");
  const std::string extra_a = tmp.Join("extraA");
  const std::string extra_b = tmp.Join("extraB");

  std::vector<FileSpec> specs;
  specs.push_back({"file_a", "", file_a, true, true});
  specs.push_back({"file_b", "", file_b, true, true});

  if (!WritePar2Set(par_path, blocksize, specs, {}) ||
      !WriteFile(extra_a, file_a) ||
      !WriteFile(extra_b, file_b))
  {
    std::cout << "FAIL findmatch_mispairs_renamed: failed to write fixtures\n";
    return false;
  }

  Par2Verifier verifier(tmp.Path());
  if (verifier.AddPar2File(par_path) != eSuccess)
  {
    std::cout << "FAIL findmatch_mispairs_renamed: AddPar2File failed\n";
    return false;
  }

  verifier.SetThreadCounts(1, 1);
  verifier.SetRenameOnly(true);
  const Result r = verifier.Verify({extra_b, extra_a});

  Par2VerifyResult vr;
  if (!verifier.GetVerifyResult(&vr))
  {
    std::cout << "FAIL findmatch_mispairs_renamed: GetVerifyResult failed\n";
    return false;
  }

  if (r == eRepairPossible && vr.renamedfilecount == 2)
  {
    std::cout << "PASS findmatch_mispairs_renamed\n";
    return true;
  }

  std::cout << "FAIL findmatch_mispairs_renamed: expected result=" << static_cast<int>(eRepairPossible)
            << " renamed=2, got result=" << static_cast<int>(r)
            << " renamed=" << vr.renamedfilecount << "\n";
  return false;
}

// Bug 6: Par2Repairer::UpdateVerificationResults leaves a stale renamedlist
// entry after VerifyFile later finds the target file complete under its own
// name.
bool TestUpdateVerificationResultsStaleRenamedList()
{
  TempDir tmp("stale_renamedlist");
  if (!tmp.Valid())
  {
    std::cout << "FAIL update_verification_results_stale_renamedlist: failed to create temp dir\n";
    return false;
  }

  const size_t blocksize = 64;
  const Bytes data = MakePattern(blocksize, 71);

  const std::string par_path = tmp.Join("set.par2");
  const std::string file_path = tmp.Join("file");
  const std::string copy_path = tmp.Join("copy");

  std::vector<FileSpec> specs;
  specs.push_back({"file", "", data, true, true});

  if (!WritePar2Set(par_path, blocksize, specs, {}) ||
      !WriteFile(copy_path, data))
  {
    std::cout << "FAIL update_verification_results_stale_renamedlist: failed to write fixtures\n";
    return false;
  }

  Par2Verifier verifier(tmp.Path());
  if (verifier.AddPar2File(par_path) != eSuccess)
  {
    std::cout << "FAIL update_verification_results_stale_renamedlist: AddPar2File failed\n";
    return false;
  }

  verifier.VerifyFile(copy_path);

  if (!WriteFile(file_path, data))
  {
    std::cout << "FAIL update_verification_results_stale_renamedlist: failed to restore file\n";
    return false;
  }

  verifier.VerifyFile(file_path);

  Par2VerifyResult vr;
  if (!verifier.GetVerifyResult(&vr))
  {
    std::cout << "FAIL update_verification_results_stale_renamedlist: GetVerifyResult failed\n";
    return false;
  }

  const std::vector<std::pair<std::string, std::string> > renamed = verifier.GetRenamedFiles();
  if (vr.completefilecount == 1 && vr.renamedfilecount == 0 && renamed.empty())
  {
    std::cout << "PASS update_verification_results_stale_renamedlist\n";
    return true;
  }

  std::cout << "FAIL update_verification_results_stale_renamedlist: expected complete=1 renamed=0 renamedlist=0, got complete="
            << vr.completefilecount << " renamed=" << vr.renamedfilecount
            << " renamedlist=" << renamed.size() << "\n";
  return false;
}

} // namespace

int main()
{
  bool all_ok = true;
  all_ok = TestMainPacketOverflowBlocksize() && all_ok;
  all_ok = TestFindMatchShortHashCollision() && all_ok;
  all_ok = TestFindMatchExtraStealsFirstBlock() && all_ok;
  all_ok = TestRenameTargetFilesNonRecoverableBackup() && all_ok;
  all_ok = TestFindMatchMispairsRenamedFiles() && all_ok;
  all_ok = TestUpdateVerificationResultsStaleRenamedList() && all_ok;
  return all_ok ? 0 : 1;
}
