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

// Independent PAR 2.0 specification conformance tests.
//
// All packet parsing, packet construction, MD5 hashing (RFC 1321), and CRC32
// calculation (ISO 3309 / IEEE 802.3 reversed polynomial 0xEDB88320) in the
// anonymous namespace below are implemented directly from the specifications,
// without calling production packet serializers or hashers to compute expected
// bytes or identifiers.
//
// Specification reference:
//   Parity Volume Set Specification v2.0
//   https://parchive.github.io/doc/Parity%20Volume%20Set%20Specification%20v2.0.html

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstring>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#ifndef _WIN32
#include <sys/wait.h>
#endif

#include "libpar2internal.h"

using namespace par2;

namespace
{

typedef std::array<u8, 16> Digest;
typedef std::array<u8, 8> MagicBytes;
typedef std::array<u8, 16> TypeBytes;

const MagicBytes kMagic = {{'P', 'A', 'R', '2', '\0', 'P', 'K', 'T'}};
const TypeBytes kTypeMain = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'M', 'a', 'i', 'n', '\0', '\0', '\0', '\0'}};
const TypeBytes kTypeFileDesc = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'F', 'i', 'l', 'e', 'D', 'e', 's', 'c'}};
const TypeBytes kTypeIfsc = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'I', 'F', 'S', 'C', '\0', '\0', '\0', '\0'}};
const TypeBytes kTypeRecvSlic = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'R', 'e', 'c', 'v', 'S', 'l', 'i', 'c'}};
const TypeBytes kTypeCreator = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'C', 'r', 'e', 'a', 't', 'o', 'r', '\0'}};
const TypeBytes kTypeUniFileN = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'U', 'n', 'i', 'F', 'i', 'l', 'e', 'N'}};
const TypeBytes kTypeUnknown = {{'P', 'A', 'R', ' ', '2', '.', '0', '\0', 'U', 'n', 'k', 'n', 'o', 'w', 'n', '!'}};

const size_t kHeaderSize = 64;
const size_t kHash16kSize = 16384;

// Explicit little-endian helpers for endianness-independent serialization.

u32 ReadLe32(const u8 *p)
{
  return (u32)p[0]
       | ((u32)p[1] << 8)
       | ((u32)p[2] << 16)
       | ((u32)p[3] << 24);
}

u64 ReadLe64(const u8 *p)
{
  return (u64)ReadLe32(p) | ((u64)ReadLe32(p + 4) << 32);
}

void WriteLe32(u8 *p, u32 v)
{
  p[0] = (u8)(v & 0xFFu);
  p[1] = (u8)((v >> 8) & 0xFFu);
  p[2] = (u8)((v >> 16) & 0xFFu);
  p[3] = (u8)((v >> 24) & 0xFFu);
}

void WriteLe64(u8 *p, u64 v)
{
  WriteLe32(p, (u32)(v & 0xFFFFFFFFu));
  WriteLe32(p + 4, (u32)(v >> 32));
}

void AppendLe32(std::vector<u8> &out, u32 v)
{
  u8 buf[4];
  WriteLe32(buf, v);
  out.insert(out.end(), buf, buf + 4);
}

void AppendLe64(std::vector<u8> &out, u64 v)
{
  u8 buf[8];
  WriteLe64(buf, v);
  out.insert(out.end(), buf, buf + 8);
}

void AppendBytes(std::vector<u8> &out, const u8 *data, size_t len)
{
  out.insert(out.end(), data, data + len);
}

std::string HexOf(const u8 *data, size_t len)
{
  static const char kHex[] = "0123456789abcdef";
  std::string s;
  s.reserve(len * 2);
  for (size_t i = 0; i < len; ++i)
  {
    s.push_back(kHex[(data[i] >> 4) & 0xF]);
    s.push_back(kHex[data[i] & 0xF]);
  }
  return s;
}

std::string HexOf(const Digest &d)
{
  return HexOf(d.data(), d.size());
}

// PAR 2.0 compares 16-byte File IDs as little-endian unsigned integers
// (matches MD5Hash::operator< in src/md5.h).
bool DigestLessLe(const Digest &a, const Digest &b)
{
  size_t index = 15;
  while (index > 0 && a[index] == b[index])
    --index;
  return a[index] < b[index];
}

struct DigestLessLeCompare
{
  bool operator()(const Digest &a, const Digest &b) const
  {
    return DigestLessLe(a, b);
  }
};

// Standalone RFC 1321 MD5 implementation.

inline u32 RotL(u32 x, u32 n)
{
  return (x << n) | (x >> (32 - n));
}

void RefMd5Transform(u32 state[4], const u8 block[64])
{
  static const u32 kShift[64] = {
    7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22,
    5,  9, 14, 20, 5,  9, 14, 20, 5,  9, 14, 20, 5,  9, 14, 20,
    4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23,
    6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21
  };
  static const u32 kTable[64] = {
    0xd76aa478u, 0xe8c7b756u, 0x242070dbu, 0xc1bdceeeu,
    0xf57c0fafu, 0x4787c62au, 0xa8304613u, 0xfd469501u,
    0x698098d8u, 0x8b44f7afu, 0xffff5bb1u, 0x895cd7beu,
    0x6b901122u, 0xfd987193u, 0xa679438eu, 0x49b40821u,
    0xf61e2562u, 0xc040b340u, 0x265e5a51u, 0xe9b6c7aau,
    0xd62f105du, 0x02441453u, 0xd8a1e681u, 0xe7d3fbc8u,
    0x21e1cde6u, 0xc33707d6u, 0xf4d50d87u, 0x455a14edu,
    0xa9e3e905u, 0xfcefa3f8u, 0x676f02d9u, 0x8d2a4c8au,
    0xfffa3942u, 0x8771f681u, 0x6d9d6122u, 0xfde5380cu,
    0xa4beea44u, 0x4bdecfa9u, 0xf6bb4b60u, 0xbebfbc70u,
    0x289b7ec6u, 0xeaa127fau, 0xd4ef3085u, 0x04881d05u,
    0xd9d4d039u, 0xe6db99e5u, 0x1fa27cf8u, 0xc4ac5665u,
    0xf4292244u, 0x432aff97u, 0xab9423a7u, 0xfc93a039u,
    0x655b59c3u, 0x8f0ccc92u, 0xffeff47du, 0x85845dd1u,
    0x6fa87e4fu, 0xfe2ce6e0u, 0xa3014314u, 0x4e0811a1u,
    0xf7537e82u, 0xbd3af235u, 0x2ad7d2bbu, 0xeb86d391u
  };

  u32 m[16];
  for (size_t i = 0; i < 16; ++i)
    m[i] = ReadLe32(block + i * 4);

  u32 a = state[0];
  u32 b = state[1];
  u32 c = state[2];
  u32 d = state[3];

  for (u32 i = 0; i < 64; ++i)
  {
    u32 f = 0;
    u32 g = 0;
    if (i < 16)
    {
      f = (b & c) | ((~b) & d);
      g = i;
    }
    else if (i < 32)
    {
      f = (d & b) | ((~d) & c);
      g = (5 * i + 1) % 16;
    }
    else if (i < 48)
    {
      f = b ^ c ^ d;
      g = (3 * i + 5) % 16;
    }
    else
    {
      f = c ^ (b | (~d));
      g = (7 * i) % 16;
    }

    const u32 tmp = d;
    d = c;
    c = b;
    b = b + RotL(a + f + kTable[i] + m[g], kShift[i]);
    a = tmp;
  }

  state[0] += a;
  state[1] += b;
  state[2] += c;
  state[3] += d;
}

Digest RefMd5(const u8 *data, size_t len)
{
  u32 state[4] = {0x67452301u, 0xefcdab89u, 0x98badcfeu, 0x10325476u};
  size_t off = 0;
  while (off + 64 <= len)
  {
    RefMd5Transform(state, data + off);
    off += 64;
  }

  u8 tail[128];
  std::memset(tail, 0, sizeof(tail));
  const size_t rem = len - off;
  if (rem > 0)
    std::memcpy(tail, data + off, rem);
  tail[rem] = 0x80;

  const size_t padded_len = (rem < 56) ? 64 : 128;
  WriteLe64(tail + padded_len - 8, (u64)len * 8);

  RefMd5Transform(state, tail);
  if (padded_len == 128)
    RefMd5Transform(state, tail + 64);

  Digest out;
  for (size_t i = 0; i < 4; ++i)
    WriteLe32(out.data() + i * 4, state[i]);
  return out;
}

Digest RefMd5(const std::vector<u8> &data)
{
  return RefMd5(data.empty() ? 0 : data.data(), data.size());
}

Digest RefMd5(const std::string &s)
{
  return RefMd5(reinterpret_cast<const u8*>(s.data()), s.size());
}

// Standalone bitwise CRC32 (ISO 3309 / IEEE 802.3, reversed polynomial 0xEDB88320).

u32 RefCrc32Update(u32 crc, const u8 *data, size_t len)
{
  for (size_t i = 0; i < len; ++i)
  {
    crc ^= data[i];
    for (int bit = 0; bit < 8; ++bit)
      crc = (crc >> 1) ^ ((crc & 1u) ? 0xEDB88320u : 0u);
  }
  return crc;
}

u32 RefCrc32(const u8 *data, size_t len)
{
  return ~RefCrc32Update(0xFFFFFFFFu, data, len);
}

u32 RefCrc32(const std::vector<u8> &data)
{
  return RefCrc32(data.empty() ? 0 : data.data(), data.size());
}

// Raw PAR 2.0 packet parser and builders.

struct ParsedPacket
{
  size_t offset = 0;
  u64 length = 0;
  Digest hash{};
  Digest setid{};
  TypeBytes type{};
  std::vector<u8> body;
};

bool ParseAllPackets(const std::vector<u8> &data, std::vector<ParsedPacket> &out, std::string &err)
{
  out.clear();
  size_t off = 0;
  while (off < data.size())
  {
    if (data.size() - off < kHeaderSize)
    {
      err = "trailing bytes shorter than 64-byte packet header at offset " + std::to_string(off);
      return false;
    }

    const u8 *hdr = data.data() + off;
    if (std::memcmp(hdr, kMagic.data(), kMagic.size()) != 0)
    {
      err = "bad packet magic at offset " + std::to_string(off);
      return false;
    }

    const u64 len = ReadLe64(hdr + 8);
    if (len < kHeaderSize)
    {
      err = "packet length < 64 at offset " + std::to_string(off);
      return false;
    }
    if ((len % 4) != 0)
    {
      err = "packet length not a multiple of 4 at offset " + std::to_string(off);
      return false;
    }
    if (len > data.size() - off)
    {
      err = "truncated packet at offset " + std::to_string(off);
      return false;
    }

    ParsedPacket pkt;
    pkt.offset = off;
    pkt.length = len;
    std::memcpy(pkt.hash.data(), hdr + 16, 16);
    std::memcpy(pkt.setid.data(), hdr + 32, 16);
    std::memcpy(pkt.type.data(), hdr + 48, 16);

    const Digest computed = RefMd5(hdr + 32, (size_t)(len - 32));
    if (computed != pkt.hash)
    {
      err = "packet hash mismatch at offset " + std::to_string(off)
          + ": got " + HexOf(pkt.hash) + ", expected " + HexOf(computed);
      return false;
    }

    pkt.body.assign(hdr + kHeaderSize, hdr + len);
    out.push_back(pkt);
    off += (size_t)len;
  }

  return true;
}

std::vector<u8> BuildRawPacket(const TypeBytes &type, const Digest &setid, const std::vector<u8> &body)
{
  const u64 total_len = kHeaderSize + body.size();
  std::vector<u8> pkt(total_len, 0);
  std::memcpy(pkt.data(), kMagic.data(), kMagic.size());
  WriteLe64(pkt.data() + 8, total_len);
  std::memcpy(pkt.data() + 32, setid.data(), 16);
  std::memcpy(pkt.data() + 48, type.data(), 16);
  if (!body.empty())
    std::memcpy(pkt.data() + kHeaderSize, body.data(), body.size());

  const Digest hash = RefMd5(pkt.data() + 32, pkt.size() - 32);
  std::memcpy(pkt.data() + 16, hash.data(), 16);
  return pkt;
}

void AppendVec(std::vector<u8> &dst, const std::vector<u8> &src)
{
  dst.insert(dst.end(), src.begin(), src.end());
}

std::vector<u8> PadTo4(const std::vector<u8> &raw)
{
  std::vector<u8> out = raw;
  while ((out.size() % 4) != 0)
    out.push_back(0);
  return out;
}

std::vector<u8> BuildMainBody(u64 slice_size, u32 recoverable_count, const std::vector<Digest> &fileids)
{
  std::vector<u8> body;
  AppendLe64(body, slice_size);
  AppendLe32(body, recoverable_count);
  for (const Digest &id : fileids)
    AppendBytes(body, id.data(), id.size());
  return body;
}

struct FileDescSpec
{
  Digest fileid{};
  Digest hashfull{};
  Digest hash16k{};
  u64 length = 0;
  std::string name;
  std::vector<u8> packet;
};

FileDescSpec BuildFileDesc(const Digest &setid, const std::string &name, const std::vector<u8> &content)
{
  FileDescSpec spec;
  spec.name = name;
  spec.length = content.size();
  spec.hashfull = RefMd5(content);
  const size_t first16k = std::min(content.size(), kHash16kSize);
  spec.hash16k = RefMd5(content.empty() ? 0 : content.data(), first16k);

  std::vector<u8> id_input;
  AppendBytes(id_input, spec.hash16k.data(), 16);
  AppendLe64(id_input, spec.length);
  AppendBytes(id_input, reinterpret_cast<const u8*>(name.data()), name.size());
  spec.fileid = RefMd5(id_input);

  std::vector<u8> name_bytes(name.begin(), name.end());
  name_bytes = PadTo4(name_bytes);

  std::vector<u8> body;
  AppendBytes(body, spec.fileid.data(), 16);
  AppendBytes(body, spec.hashfull.data(), 16);
  AppendBytes(body, spec.hash16k.data(), 16);
  AppendLe64(body, spec.length);
  AppendVec(body, name_bytes);

  spec.packet = BuildRawPacket(kTypeFileDesc, setid, body);
  return spec;
}

std::vector<u8> BuildIfscPacket(const Digest &setid, const Digest &fileid,
                                const std::vector<u8> &content, u64 slice_size)
{
  std::vector<u8> body;
  AppendBytes(body, fileid.data(), 16);

  const size_t slice_count = content.empty() ? 0 : (size_t)((content.size() + slice_size - 1) / slice_size);
  std::vector<u8> slice((size_t)slice_size, 0);
  for (size_t i = 0; i < slice_count; ++i)
  {
    std::fill(slice.begin(), slice.end(), 0);
    const size_t off = i * (size_t)slice_size;
    const size_t n = std::min((size_t)slice_size, content.size() - off);
    std::memcpy(slice.data(), content.data() + off, n);
    const Digest md5 = RefMd5(slice);
    const u32 crc = RefCrc32(slice);
    AppendBytes(body, md5.data(), 16);
    AppendLe32(body, crc);
  }

  return BuildRawPacket(kTypeIfsc, setid, body);
}

std::vector<u8> BuildCreatorPacket(const Digest &setid, const std::string &creator)
{
  std::vector<u8> body(creator.begin(), creator.end());
  body = PadTo4(body);
  return BuildRawPacket(kTypeCreator, setid, body);
}

std::vector<u8> BuildUnicodeNamePacket(const Digest &setid, const Digest &fileid,
                                       const std::vector<u16> &utf16_units)
{
  std::vector<u8> body;
  AppendBytes(body, fileid.data(), 16);
  std::vector<u8> raw;
  for (u16 unit : utf16_units)
  {
    raw.push_back((u8)(unit & 0xFFu));
    raw.push_back((u8)((unit >> 8) & 0xFFu));
  }
  raw = PadTo4(raw);
  AppendVec(body, raw);
  return BuildRawPacket(kTypeUniFileN, setid, body);
}

std::vector<u8> MakeBytes(size_t len, u32 seed)
{
  std::vector<u8> out(len);
  u32 state = seed;
  for (size_t i = 0; i < len; ++i)
  {
    state = state * 1664525u + 1013904223u;
    out[i] = (u8)((state >> 24) ^ (state >> 16));
  }
  return out;
}

void RemoveFile(const std::string &path)
{
  DiskFile file;
  if (file.Open(path))
  {
    file.Close();
    file.Delete();
  }
}

bool WriteBinaryFile(const std::string &path, const std::vector<u8> &data)
{
  RemoveFile(path);
  DiskFile file;
  if (!file.Create(path, data.size()))
    return false;
  bool ok = true;
  if (!data.empty())
    ok = file.Write(0, data.data(), data.size());
  if (!file.Close())
    ok = false;
  if (!ok)
    RemoveFile(path);
  return ok;
}

bool ReadBinaryFile(const std::string &path, std::vector<u8> &out)
{
  out.clear();
  DiskFile file;
  if (!file.Open(path))
    return false;
  const u64 size = file.FileSize();
  if (size > (u64)std::numeric_limits<size_t>::max())
  {
    file.Close();
    return false;
  }
  out.resize((size_t)size);
  bool ok = true;
  if (size > 0)
    ok = file.Read(0, out.data(), (size_t)size);
  if (!file.Close())
    ok = false;
  if (!ok)
    out.clear();
  return ok;
}

void RemoveFiles(const std::vector<std::string> &paths)
{
  for (const std::string &p : paths)
    RemoveFile(p);
}

void RemoveDirTree(const std::string &dir)
{
  if (DiskFile::DirectoryExists(dir))
  {
    std::unique_ptr<std::list<std::string>> subdirs = DiskFile::FindDirectories(dir);
    if (subdirs)
    {
      for (const std::string &sub : *subdirs)
      {
        if (sub != dir)
          RemoveDirTree(sub);
      }
    }
    std::unique_ptr<std::list<std::string>> files = DiskFile::FindFiles(dir, "*", false);
    if (files)
    {
      for (const std::string &f : *files)
        RemoveFile(f);
    }
  }
#ifdef _WIN32
  std::wstring wpath;
  if (utf8::Utf8ToWide(dir, wpath))
    ::RemoveDirectoryW(wpath.c_str());
#else
  rmdir(dir.c_str());
#endif
}

struct TempDirGuard
{
  std::string path;

  explicit TempDirGuard(const std::string &p) : path(p)
  {
    Clean();
    DiskFile df;
    df.CreateParentDirectory(Join(p, ".placeholder"));
  }

  ~TempDirGuard()
  {
    Clean();
  }

  TempDirGuard(const TempDirGuard &) = delete;
  TempDirGuard &operator=(const TempDirGuard &) = delete;

  static std::string Join(const std::string &dir, const std::string &name)
  {
    return dir + PATHSEP + name;
  }

  void Clean() const
  {
    RemoveDirTree(path);
  }
};

bool IsKnownPacketType(const TypeBytes &t)
{
  return t == kTypeMain || t == kTypeFileDesc || t == kTypeIfsc
      || t == kTypeRecvSlic || t == kTypeCreator || t == kTypeUniFileN;
}

// Verify minimal zero-padding to a 4-byte boundary for ASCII string fields.
bool ExtractMinimalPaddedAscii(const std::vector<u8> &body, size_t start,
                               std::string &out, std::string &err)
{
  if (body.size() <= start)
  {
    err = "empty padded ASCII field";
    return false;
  }
  if ((body.size() - start) % 4 != 0)
  {
    err = "padded ASCII field length not a multiple of 4";
    return false;
  }
  size_t end = body.size();
  while (end > start && body[end - 1] == 0)
    --end;
  if (end == start)
  {
    err = "ASCII field contains only zero padding";
    return false;
  }
  const size_t pad = body.size() - end;
  if (pad >= 4)
  {
    err = "excessive zero padding (" + std::to_string(pad) + " bytes)";
    return false;
  }
  out.assign(reinterpret_cast<const char*>(body.data() + start), end - start);
  for (size_t i = start; i < end; ++i)
  {
    if (body[i] == 0)
    {
      err = "embedded NUL byte inside ASCII field";
      return false;
    }
  }
  return true;
}

Result CreatePar2Set(const std::string &base, const std::vector<std::string> &sources,
                     u64 blocksize, u32 recovery_count, u32 first_block = 0)
{
  Par2Creator creator(".");
  creator.SetSourceFiles(sources);
  creator.SetBlockSize(blocksize);
  creator.SetRecoveryBlockCount(recovery_count);
  creator.SetFirstRecoveryBlock(first_block);
  if (recovery_count > 0)
    creator.SetRecoveryFileScheme(scUniform, 1);
  return creator.Create(base);
}

// Self-check independent MD5 and CRC32 reference helpers against standard vectors.
bool TestReferenceHelpers()
{
  const std::string empty_hex = HexOf(RefMd5(""));
  if (empty_hex != "d41d8cd98f00b204e9800998ecf8427e")
  {
    std::cerr << "RefMd5(\"\") = " << empty_hex << std::endl;
    return false;
  }
  const std::string abc_hex = HexOf(RefMd5("abc"));
  if (abc_hex != "900150983cd24fb0d6963f7d28e17f72")
  {
    std::cerr << "RefMd5(\"abc\") = " << abc_hex << std::endl;
    return false;
  }
  // 56-byte input exercises the two-block padding branch (padded_len == 128).
  const std::string pad2_hex = HexOf(RefMd5("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"));
  if (pad2_hex != "8215ef0796a20bcaaae116d3876c664a")
  {
    std::cerr << "RefMd5(56-byte RFC 1321 vector) = " << pad2_hex << std::endl;
    return false;
  }
  // 80-byte input exercises a full compression block plus tail block.
  const std::string mb_hex = HexOf(RefMd5(
      "1234567890123456789012345678901234567890"
      "1234567890123456789012345678901234567890"));
  if (mb_hex != "57edf4a22be3c955ac49da2e2107b67a")
  {
    std::cerr << "RefMd5(80-byte RFC 1321 vector) = " << mb_hex << std::endl;
    return false;
  }
  // Verify little-endian 16-byte unsigned integer ordering (byte 15 is MSB).
  Digest le_small{};
  Digest le_large{};
  le_small[0] = 0xFF;
  le_small[15] = 0x01;
  le_large[0] = 0x00;
  le_large[15] = 0x02;
  if (!DigestLessLe(le_small, le_large) || DigestLessLe(le_large, le_small)
      || DigestLessLe(le_small, le_small))
  {
    std::cerr << "DigestLessLe failed little-endian comparison check" << std::endl;
    return false;
  }
  const u8 digits[] = "123456789";
  const u32 crc = RefCrc32(digits, 9);
  if (crc != 0xCBF43926u)
  {
    std::cerr << "RefCrc32(\"123456789\") = " << std::hex << crc << std::dec << std::endl;
    return false;
  }
  return true;
}

// 1. Packet header (PAR 2.0 spec: "Packet format").
bool TestPacketHeader()
{
  const std::string src1 = "spec_hdr_1.bin";
  const std::string src2 = "spec_hdr_2.bin";
  const std::string base = "spec_hdr";
  const std::string idx = base + ".par2";
  const std::string vol = base + ".vol0+3.par2";
  std::vector<std::string> cleanup = {src1, src2, idx, vol};

  if (!WriteBinaryFile(src1, MakeBytes(2500, 101))
      || !WriteBinaryFile(src2, MakeBytes(1024, 102)))
  {
    RemoveFiles(cleanup);
    return false;
  }

  if (CreatePar2Set(base, {src1, src2}, 1024, 3) != eSuccess)
  {
    std::cerr << "CreatePar2Set failed" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  std::vector<u8> idx_bytes;
  std::vector<u8> vol_bytes;
  if (!ReadBinaryFile(idx, idx_bytes) || !ReadBinaryFile(vol, vol_bytes))
  {
    std::cerr << "failed reading generated PAR2 files" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  std::vector<ParsedPacket> idx_pkts;
  std::vector<ParsedPacket> vol_pkts;
  std::string err;
  if (!ParseAllPackets(idx_bytes, idx_pkts, err))
  {
    std::cerr << "index file parse error: " << err << std::endl;
    RemoveFiles(cleanup);
    return false;
  }
  if (!ParseAllPackets(vol_bytes, vol_pkts, err))
  {
    std::cerr << "volume file parse error: " << err << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  if (idx_pkts.empty() || vol_pkts.empty())
  {
    std::cerr << "expected non-empty index and volume packets" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  const Digest setid = idx_pkts[0].setid;
  bool seen_main = false, seen_desc = false, seen_ifsc = false, seen_creator = false, seen_recv = false;

  auto check_stream = [&](const std::vector<ParsedPacket> &pkts) -> bool {
    for (const ParsedPacket &p : pkts)
    {
      if (p.setid != setid)
      {
        std::cerr << "inconsistent recovery set id at offset " << p.offset << std::endl;
        return false;
      }
      if (!IsKnownPacketType(p.type))
      {
        std::cerr << "unknown packet type at offset " << p.offset << std::endl;
        return false;
      }
      if (p.type == kTypeMain) seen_main = true;
      if (p.type == kTypeFileDesc) seen_desc = true;
      if (p.type == kTypeIfsc) seen_ifsc = true;
      if (p.type == kTypeCreator) seen_creator = true;
      if (p.type == kTypeRecvSlic) seen_recv = true;
    }
    return true;
  };

  const bool ok = check_stream(idx_pkts) && check_stream(vol_pkts)
      && seen_main && seen_desc && seen_ifsc && seen_creator && seen_recv;
  RemoveFiles(cleanup);
  if (!ok)
    std::cerr << "missing expected packet types in header test" << std::endl;
  return ok;
}

// 2. Main packet (PAR 2.0 spec: "Main packet").
bool TestMainPacket()
{
  const u64 slice_size = 512;
  const std::vector<std::string> sources = {
    "spec_main_d.bin", "spec_main_b.bin", "spec_main_c.bin", "spec_main_a.bin"
  };
  const std::string base = "spec_main";
  const std::string idx = base + ".par2";
  std::vector<std::string> cleanup = sources;
  cleanup.push_back(idx);

  for (size_t i = 0; i < sources.size(); ++i)
  {
    if (!WriteBinaryFile(sources[i], MakeBytes(700 + i * 333, (u32)(200 + i))))
    {
      RemoveFiles(cleanup);
      return false;
    }
  }

  if (CreatePar2Set(base, sources, slice_size, 0) != eSuccess)
  {
    RemoveFiles(cleanup);
    return false;
  }

  std::vector<u8> bytes;
  std::vector<ParsedPacket> pkts;
  std::string err;
  if (!ReadBinaryFile(idx, bytes) || !ParseAllPackets(bytes, pkts, err))
  {
    std::cerr << "main packet parse error: " << err << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  const ParsedPacket *main_pkt = 0;
  std::set<Digest, DigestLessLeCompare> desc_ids;
  for (const ParsedPacket &p : pkts)
  {
    if (p.type == kTypeMain)
    {
      if (main_pkt != 0)
      {
        std::cerr << "duplicate Main packet" << std::endl;
        RemoveFiles(cleanup);
        return false;
      }
      main_pkt = &p;
    }
    else if (p.type == kTypeFileDesc && p.body.size() >= 16)
    {
      Digest id;
      std::memcpy(id.data(), p.body.data(), 16);
      desc_ids.insert(id);
    }
  }

  bool ok = false;
  if (!main_pkt)
  {
    std::cerr << "Main packet missing" << std::endl;
  }
  else if (main_pkt->body.size() != 12 + sources.size() * 16)
  {
    std::cerr << "unexpected Main body size " << main_pkt->body.size() << std::endl;
  }
  else
  {
    const u64 parsed_slice = ReadLe64(main_pkt->body.data());
    const u32 rec_count = ReadLe32(main_pkt->body.data() + 8);
    const Digest expected_setid = RefMd5(main_pkt->body);

    ok = (parsed_slice == slice_size)
      && (parsed_slice != 0 && (parsed_slice % 4) == 0)
      && (rec_count == sources.size())
      && (main_pkt->setid == expected_setid);

    std::set<Digest, DigestLessLeCompare> main_ids;
    for (size_t i = 0; i < rec_count; ++i)
    {
      Digest cur;
      std::memcpy(cur.data(), main_pkt->body.data() + 12 + i * 16, 16);
      main_ids.insert(cur);
      if (i > 0)
      {
        Digest prev;
        std::memcpy(prev.data(), main_pkt->body.data() + 12 + (i - 1) * 16, 16);
        if (!DigestLessLe(prev, cur))
        {
          std::cerr << "Main packet recovery set File IDs not strictly sorted (little-endian)" << std::endl;
          ok = false;
        }
      }
    }
    if (main_ids != desc_ids)
    {
      std::cerr << "Main packet File IDs do not match FileDesc packets" << std::endl;
      ok = false;
    }
  }

  RemoveFiles(cleanup);
  if (!ok)
    return false;

  // Non-recovery set File IDs (sorted independently after recovery set IDs).
  const std::string nr_par = "spec_main_nonrec.par2";
  std::vector<u8> c_r1 = MakeBytes(512, 301);
  std::vector<u8> c_r2 = MakeBytes(512, 302);
  std::vector<u8> c_n1 = MakeBytes(256, 303);
  std::vector<u8> c_n2 = MakeBytes(256, 304);
  const std::string fn_r1 = "spec_nr_r1.bin";
  const std::string fn_r2 = "spec_nr_r2.bin";
  const std::string fn_n1 = "spec_nr_n1.bin";
  const std::string fn_n2 = "spec_nr_n2.bin";
  cleanup = {nr_par, fn_r1, fn_r2, fn_n1, fn_n2};

  if (!WriteBinaryFile(fn_r1, c_r1) || !WriteBinaryFile(fn_r2, c_r2)
      || !WriteBinaryFile(fn_n1, c_n1) || !WriteBinaryFile(fn_n2, c_n2))
  {
    std::cerr << "failed writing non-recovery set source files" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Digest dummy{};
  FileDescSpec d_r1 = BuildFileDesc(dummy, fn_r1, c_r1);
  FileDescSpec d_r2 = BuildFileDesc(dummy, fn_r2, c_r2);
  FileDescSpec d_n1 = BuildFileDesc(dummy, fn_n1, c_n1);
  FileDescSpec d_n2 = BuildFileDesc(dummy, fn_n2, c_n2);

  std::vector<Digest> rec_ids = {d_r1.fileid, d_r2.fileid};
  std::vector<Digest> nonrec_ids = {d_n1.fileid, d_n2.fileid};
  std::sort(rec_ids.begin(), rec_ids.end(), DigestLessLe);
  std::sort(nonrec_ids.begin(), nonrec_ids.end(), DigestLessLe);

  std::vector<Digest> all_ids = rec_ids;
  all_ids.insert(all_ids.end(), nonrec_ids.begin(), nonrec_ids.end());

  const std::vector<u8> main_body = BuildMainBody(512, 2, all_ids);
  const Digest setid = RefMd5(main_body);

  std::vector<u8> stream;
  AppendVec(stream, BuildRawPacket(kTypeMain, setid, main_body));
  AppendVec(stream, BuildFileDesc(setid, fn_r1, c_r1).packet);
  AppendVec(stream, BuildFileDesc(setid, fn_r2, c_r2).packet);
  AppendVec(stream, BuildFileDesc(setid, fn_n1, c_n1).packet);
  AppendVec(stream, BuildFileDesc(setid, fn_n2, c_n2).packet);
  AppendVec(stream, BuildIfscPacket(setid, d_r1.fileid, c_r1, 512));
  AppendVec(stream, BuildIfscPacket(setid, d_r2.fileid, c_r2, 512));

  if (!WriteBinaryFile(nr_par, stream))
  {
    std::cerr << "failed writing non-recovery set PAR2 file" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Par2Verifier verifier(".");
  const Result add_res = verifier.AddPar2File(nr_par, false);
  Par2SetInfo info;
  std::vector<Par2FileInfo> finfos;
  ok = (add_res == eSuccess)
    && verifier.GetSetInfo(&info)
    && info.setid == setid
    && info.recoverablefilecount == 2
    && info.otherfilecount == 2
    && verifier.GetFileInfo(&finfos)
    && finfos.size() == 4
    && verifier.Verify() == eSuccess;

  if (ok)
  {
    for (const Par2FileInfo &fi : finfos)
    {
      const bool is_nonrec = (fi.filename == fn_n1 || fi.filename == fn_n2);
      if (is_nonrec && fi.blockcount != 0)
        ok = false;
      if (!is_nonrec && fi.blockcount != 1)
        ok = false;
    }
  }

  RemoveFiles(cleanup);
  if (!ok)
    std::cerr << "non-recovery set Main packet check failed" << std::endl;
  return ok;
}

// 3. File Description packet (PAR 2.0 spec: "File Description packet").
bool TestFileDescriptionPacket()
{
  struct Sample
  {
    std::string name;
    size_t size;
    u32 seed;
  };
  // Filenames cover all length % 4 classes (0, 1, 2, 3); sizes cover <16k, ==16k, >16k.
  const std::vector<Sample> samples = {
    {"abcd.bin", 123, 401},       // len 8 (mod 4 == 0, 0 pad bytes)
    {"a.bin", 16384, 402},        // len 5 (mod 4 == 1, 3 pad bytes)
    {"ab.bin", 20001, 403},       // len 6 (mod 4 == 2, 2 pad bytes)
    {"abc.bin", 3, 404}           // len 7 (mod 4 == 3, 1 pad byte)
  };

  const std::string base = "spec_desc";
  const std::string idx = base + ".par2";
  std::vector<std::string> cleanup = {idx};
  std::vector<std::string> sources;
  std::map<std::string, std::vector<u8> > contents;

  for (const Sample &s : samples)
  {
    std::vector<u8> data = MakeBytes(s.size, s.seed);
    if (!WriteBinaryFile(s.name, data))
    {
      RemoveFiles(cleanup);
      return false;
    }
    sources.push_back(s.name);
    cleanup.push_back(s.name);
    contents[s.name] = std::move(data);
  }

  if (CreatePar2Set(base, sources, 1024, 0) != eSuccess)
  {
    RemoveFiles(cleanup);
    return false;
  }

  std::vector<u8> bytes;
  std::vector<ParsedPacket> pkts;
  std::string err;
  if (!ReadBinaryFile(idx, bytes) || !ParseAllPackets(bytes, pkts, err))
  {
    std::cerr << "desc packet parse error: " << err << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  size_t found = 0;
  std::set<std::string> seen_names;
  std::set<Digest, DigestLessLeCompare> seen_ids;
  bool ok = true;
  for (const ParsedPacket &p : pkts)
  {
    if (p.type != kTypeFileDesc)
      continue;
    ++found;

    if (p.body.size() < 56 + 4)
    {
      std::cerr << "FileDesc body too short" << std::endl;
      ok = false;
      break;
    }

    Digest fileid, hashfull, hash16k;
    std::memcpy(fileid.data(), p.body.data(), 16);
    std::memcpy(hashfull.data(), p.body.data() + 16, 16);
    std::memcpy(hash16k.data(), p.body.data() + 32, 16);
    const u64 filelen = ReadLe64(p.body.data() + 48);

    std::string name;
    if (!ExtractMinimalPaddedAscii(p.body, 56, name, err))
    {
      std::cerr << "FileDesc filename padding error: " << err << std::endl;
      ok = false;
      break;
    }

    if (!seen_names.insert(name).second || !seen_ids.insert(fileid).second)
    {
      std::cerr << "duplicate FileDesc entry for " << name << std::endl;
      ok = false;
      break;
    }

    const auto it = contents.find(name);
    if (it == contents.end())
    {
      std::cerr << "unexpected FileDesc filename: " << name << std::endl;
      ok = false;
      break;
    }
    const std::vector<u8> &data = it->second;
    const Digest exp_full = RefMd5(data);
    const Digest exp_16k = RefMd5(data.data(), std::min(data.size(), kHash16kSize));

    std::vector<u8> id_in;
    AppendBytes(id_in, exp_16k.data(), 16);
    AppendLe64(id_in, data.size());
    AppendBytes(id_in, reinterpret_cast<const u8*>(name.data()), name.size());
    const Digest exp_id = RefMd5(id_in);

    if (filelen != data.size() || hashfull != exp_full || hash16k != exp_16k || fileid != exp_id)
    {
      std::cerr << "FileDesc field mismatch for " << name << std::endl;
      ok = false;
    }
    if (data.size() <= kHash16kSize && hashfull != hash16k)
    {
      std::cerr << "FileDesc hash16k != hashfull for small file " << name << std::endl;
      ok = false;
    }
    if (data.size() > kHash16kSize && hashfull == hash16k)
    {
      std::cerr << "FileDesc hash16k unexpectedly equals hashfull for " << name << std::endl;
      ok = false;
    }
  }

  RemoveFiles(cleanup);
  return ok && found == samples.size()
      && seen_names.size() == samples.size()
      && seen_ids.size() == samples.size();
}

// 4. Input File Slice Checksum packet (PAR 2.0 spec: "Input File Slice Checksum packet").
bool TestIfscPacket()
{
  const u64 slice_size = 1024;
  struct Sample
  {
    std::string name;
    size_t size;
    u32 seed;
  };
  const std::vector<Sample> samples = {
    {"spec_ifsc_1.bin", 1, 501},
    {"spec_ifsc_1023.bin", 1023, 502},
    {"spec_ifsc_1024.bin", 1024, 503},
    {"spec_ifsc_1025.bin", 1025, 504},
    {"spec_ifsc_20001.bin", 20001, 505}
  };

  const std::string base = "spec_ifsc";
  const std::string idx = base + ".par2";
  std::vector<std::string> cleanup = {idx};
  std::vector<std::string> sources;
  std::map<Digest, std::pair<std::string, std::vector<u8> >, DigestLessLeCompare> by_id;

  for (const Sample &s : samples)
  {
    std::vector<u8> data = MakeBytes(s.size, s.seed);
    if (!WriteBinaryFile(s.name, data))
    {
      RemoveFiles(cleanup);
      return false;
    }
    sources.push_back(s.name);
    cleanup.push_back(s.name);
    Digest dummy{};
    const FileDescSpec spec = BuildFileDesc(dummy, s.name, data);
    by_id[spec.fileid] = std::make_pair(s.name, std::move(data));
  }

  if (CreatePar2Set(base, sources, slice_size, 0) != eSuccess)
  {
    RemoveFiles(cleanup);
    return false;
  }

  std::vector<u8> bytes;
  std::vector<ParsedPacket> pkts;
  std::string err;
  if (!ReadBinaryFile(idx, bytes) || !ParseAllPackets(bytes, pkts, err))
  {
    std::cerr << "IFSC parse error: " << err << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Par2Verifier verifier(".");
  bool ok = (verifier.AddPar2File(idx, false) == eSuccess);

  size_t found = 0;
  std::set<Digest, DigestLessLeCompare> seen_ids;
  for (const ParsedPacket &p : pkts)
  {
    if (p.type != kTypeIfsc)
      continue;
    ++found;

    if (p.body.size() < 16)
    {
      std::cerr << "IFSC body too short" << std::endl;
      ok = false;
      break;
    }

    Digest fileid;
    std::memcpy(fileid.data(), p.body.data(), 16);
    if (!seen_ids.insert(fileid).second)
    {
      std::cerr << "duplicate IFSC entry for File ID" << std::endl;
      ok = false;
      break;
    }
    const auto it = by_id.find(fileid);
    if (it == by_id.end())
    {
      std::cerr << "IFSC references unknown File ID" << std::endl;
      ok = false;
      break;
    }

    const std::string &name = it->second.first;
    const std::vector<u8> &data = it->second.second;
    const size_t exp_slices = (data.size() + (size_t)slice_size - 1) / (size_t)slice_size;

    if (p.body.size() != 16 + exp_slices * 20)
    {
      std::cerr << "IFSC size mismatch for " << name << std::endl;
      ok = false;
      break;
    }

    std::vector<u32> api_crcs;
    std::vector<Digest> api_md5s;
    if (!verifier.GetBlockChecksums(name, &api_crcs, &api_md5s)
        || api_crcs.size() != exp_slices || api_md5s.size() != exp_slices)
    {
      std::cerr << "GetBlockChecksums mismatch for " << name << std::endl;
      ok = false;
      break;
    }

    std::vector<u8> slice((size_t)slice_size, 0);
    for (size_t i = 0; i < exp_slices; ++i)
    {
      std::fill(slice.begin(), slice.end(), 0);
      const size_t off = i * (size_t)slice_size;
      const size_t n = std::min((size_t)slice_size, data.size() - off);
      std::memcpy(slice.data(), data.data() + off, n);

      const Digest exp_md5 = RefMd5(slice);
      const u32 exp_crc = RefCrc32(slice);

      const u8 *entry = p.body.data() + 16 + i * 20;
      Digest got_md5;
      std::memcpy(got_md5.data(), entry, 16);
      const u32 got_crc = ReadLe32(entry + 16);

      if (got_md5 != exp_md5 || got_crc != exp_crc
          || api_md5s[i] != exp_md5 || api_crcs[i] != exp_crc)
      {
        std::cerr << "IFSC entry mismatch for " << name << " slice " << i << std::endl;
        ok = false;
        break;
      }
    }
  }

  RemoveFiles(cleanup);
  return ok && found == samples.size() && seen_ids.size() == samples.size();
}

// 5. Recovery Slice packet (PAR 2.0 spec: "Recovery Slice packet").
bool TestRecoverySlicePacket()
{
  const u64 slice_size = 1024;
  const std::string src = "spec_recv.bin";
  const std::vector<u8> orig = MakeBytes(4500, 601);

  auto check_case = [&](const std::string &base, u32 first_exp, u32 count, bool test_repair) -> bool {
    const std::string idx = base + ".par2";
    const std::string vol = base + ".vol" + std::to_string(first_exp) + "+" + std::to_string(count) + ".par2";
    std::vector<std::string> cleanup = {idx, vol};

    if (CreatePar2Set(base, {src}, slice_size, count, first_exp) != eSuccess)
    {
      RemoveFiles(cleanup);
      return false;
    }

    std::vector<u8> idx_bytes, vol_bytes;
    std::vector<ParsedPacket> idx_pkts, vol_pkts;
    std::string err;
    if (!ReadBinaryFile(idx, idx_bytes) || !ReadBinaryFile(vol, vol_bytes)
        || !ParseAllPackets(idx_bytes, idx_pkts, err)
        || !ParseAllPackets(vol_bytes, vol_pkts, err))
    {
      std::cerr << "recovery packet parse error: " << err << std::endl;
      RemoveFiles(cleanup);
      return false;
    }

    if (idx_pkts.empty())
    {
      std::cerr << "expected non-empty index packets in recovery test" << std::endl;
      RemoveFiles(cleanup);
      return false;
    }

    Digest setid = idx_pkts[0].setid;
    std::vector<u32> exponents;
    bool ok = true;
    for (const ParsedPacket &p : vol_pkts)
    {
      if (p.type != kTypeRecvSlic)
        continue;
      if (p.setid != setid || p.body.size() != 4 + slice_size)
      {
        std::cerr << "invalid Recovery Slice packet size or set ID" << std::endl;
        ok = false;
        break;
      }
      exponents.push_back(ReadLe32(p.body.data()));
    }

    std::sort(exponents.begin(), exponents.end());
    if (exponents.size() != count)
    {
      std::cerr << "expected " << count << " recovery packets, got " << exponents.size() << std::endl;
      ok = false;
    }
    for (u32 i = 0; i < count && ok; ++i)
    {
      if (exponents[i] != first_exp + i)
      {
        std::cerr << "unexpected exponent " << exponents[i] << " at index " << i << std::endl;
        ok = false;
      }
    }

    if (ok && test_repair)
    {
      std::vector<u8> damaged = orig;
      damaged[17] ^= 0x5Au;
      ok = WriteBinaryFile(src, damaged);
      if (!ok)
        std::cerr << "failed writing damaged source file in recovery test" << std::endl;

      Par2Verifier verifier(".");
      ok = ok
        && (verifier.AddPar2File(idx, true) == eSuccess)
        && (verifier.Verify() == eRepairPossible)
        && (verifier.Repair() == eSuccess);

      std::vector<u8> repaired;
      if (ok)
        ok = ReadBinaryFile(src, repaired) && (repaired == orig);

      for (const std::string &backup : verifier.GetBackupFiles())
        RemoveFile(backup);
      if (!WriteBinaryFile(src, orig))
      {
        std::cerr << "failed restoring source file in recovery test" << std::endl;
        ok = false;
      }
    }

    RemoveFiles(cleanup);
    return ok;
  };

  if (!WriteBinaryFile(src, orig))
    return false;
  const bool ok1 = check_case("spec_recv_a", 0, 4, true);
  const bool ok2 = check_case("spec_recv_b", 5, 2, true);
  RemoveFile(src);
  return ok1 && ok2;
}

// 6. Creator packet (PAR 2.0 spec: "Creator packet").
bool TestCreatorPacket()
{
  const std::string src = "spec_creator.bin";
  const std::string base = "spec_creator";
  const std::string idx = base + ".par2";
  std::vector<std::string> cleanup = {src, idx};

  if (!WriteBinaryFile(src, MakeBytes(100, 701))
      || CreatePar2Set(base, {src}, 512, 0) != eSuccess)
  {
    RemoveFiles(cleanup);
    return false;
  }

  std::vector<u8> bytes;
  std::vector<ParsedPacket> pkts;
  std::string err;
  if (!ReadBinaryFile(idx, bytes) || !ParseAllPackets(bytes, pkts, err))
  {
    std::cerr << "creator parse error: " << err << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  std::string raw_creator;
  size_t count = 0;
  bool ok = true;
  for (const ParsedPacket &p : pkts)
  {
    if (p.type != kTypeCreator)
      continue;
    ++count;
    if (!ExtractMinimalPaddedAscii(p.body, 0, raw_creator, err))
    {
      std::cerr << "creator padding error: " << err << std::endl;
      ok = false;
      break;
    }
    for (unsigned char ch : raw_creator)
    {
      if (ch < 0x20 || ch >= 0x7F)
      {
        std::cerr << "non-printable ASCII byte in Creator packet" << std::endl;
        ok = false;
        break;
      }
    }
  }

  Par2Verifier verifier(".");
  Par2SetInfo info;
  ok = ok && count == 1
    && verifier.AddPar2File(idx, false) == eSuccess
    && verifier.GetSetInfo(&info)
    && info.creator == raw_creator;
  RemoveFiles(cleanup);

  if (!ok)
    return false;

  // Verify Creator packet padding handling for all length % 4 classes.
  const std::vector<u8> content = MakeBytes(512, 702);
  const std::vector<std::string> labels = {"abcd", "abcde", "abcdef", "abcdefg"};
  for (size_t i = 0; i < labels.size(); ++i)
  {
    const std::string ppath = "spec_creator_pad_" + std::to_string(i) + ".par2";
    Digest dummy{};
    FileDescSpec d = BuildFileDesc(dummy, "dummy.bin", content);
    const std::vector<u8> main_body = BuildMainBody(512, 1, {d.fileid});
    const Digest setid = RefMd5(main_body);

    std::vector<u8> stream;
    AppendVec(stream, BuildRawPacket(kTypeMain, setid, main_body));
    AppendVec(stream, BuildFileDesc(setid, "dummy.bin", content).packet);
    AppendVec(stream, BuildCreatorPacket(setid, labels[i]));
    if (!WriteBinaryFile(ppath, stream))
    {
      std::cerr << "failed writing Creator alignment PAR2 file " << ppath << std::endl;
      return false;
    }

    Par2Verifier v(".");
    Par2SetInfo ci;
    const bool case_ok = v.AddPar2File(ppath, false) == eSuccess
                      && v.GetSetInfo(&ci)
                      && ci.creator == labels[i];
    RemoveFile(ppath);
    if (!case_ok)
    {
      std::cerr << "Creator packet alignment failed for \"" << labels[i] << "\"" << std::endl;
      return false;
    }
  }

  return true;
}

// 7. Optional packets and edge cases:
//    - Unicode Filename packet (Optional PAR 2.0 Packets; UTF-16LE convention)
//    - Zero-byte file handling (creator exclusion + verifier handling)
//    - Exact slice boundary and non-4-byte-aligned file sizes
//    - Skipping unknown optional packets before, inside, and after critical packets
bool TestOptionalPacketsAndEdgeCases()
{
  // 7a. Unicode Filename packet produced by Par2Creator (UTF-16LE with surrogate pair).
  //     "café_\U0001F600.bin" -> UTF-16LE units: c,a,f,U+00E9,_,U+D83D,U+DE00,.,b,i,n (11 units = 22 bytes, +2 pad).
  //     "café_x.bin" -> 10 UTF-16LE units = 20 bytes (+0 pad).
  const std::string uni_name_pad2 = "caf\xc3\xa9_\xf0\x9f\x98\x80.bin";
  const std::string uni_name_pad0 = "caf\xc3\xa9_x.bin";
  const std::vector<u16> expected_units_pad2 = {
    'c', 'a', 'f', 0x00E9, '_', 0xD83D, 0xDE00, '.', 'b', 'i', 'n'
  };
  const std::vector<u16> expected_units_pad0 = {
    'c', 'a', 'f', 0x00E9, '_', 'x', '.', 'b', 'i', 'n'
  };

  const std::string uni_base = "spec_uni";
  const std::string uni_idx = uni_base + ".par2";
  std::vector<std::string> cleanup = {uni_name_pad2, uni_name_pad0, uni_idx};

  if (!WriteBinaryFile(uni_name_pad2, MakeBytes(600, 801))
      || !WriteBinaryFile(uni_name_pad0, MakeBytes(512, 802))
      || CreatePar2Set(uni_base, {uni_name_pad2, uni_name_pad0}, 512, 0) != eSuccess)
  {
    RemoveFiles(cleanup);
    std::cerr << "failed creating Unicode filename set" << std::endl;
    return false;
  }

  std::vector<u8> uni_bytes;
  std::vector<ParsedPacket> uni_pkts;
  std::string err;
  if (!ReadBinaryFile(uni_idx, uni_bytes) || !ParseAllPackets(uni_bytes, uni_pkts, err))
  {
    RemoveFiles(cleanup);
    std::cerr << "failed parsing Unicode set: " << err << std::endl;
    return false;
  }

  std::set<Digest, DigestLessLeCompare> desc_ids;
  size_t uni_count = 0;
  bool matched_pad2 = false;
  bool matched_pad0 = false;
  for (const ParsedPacket &p : uni_pkts)
  {
    if (p.type == kTypeFileDesc && p.body.size() >= 16)
    {
      Digest id;
      std::memcpy(id.data(), p.body.data(), 16);
      desc_ids.insert(id);
    }
  }
  for (const ParsedPacket &p : uni_pkts)
  {
    if (p.type != kTypeUniFileN)
      continue;
    ++uni_count;
    if (p.body.size() <= 16 || ((p.body.size() - 16) % 4) != 0)
    {
      RemoveFiles(cleanup);
      std::cerr << "invalid UniFileN body length" << std::endl;
      return false;
    }
    Digest id;
    std::memcpy(id.data(), p.body.data(), 16);
    if (desc_ids.count(id) == 0)
    {
      RemoveFiles(cleanup);
      std::cerr << "UniFileN File ID not present in FileDesc packets" << std::endl;
      return false;
    }
    std::vector<u16> units;
    for (size_t off = 16; off + 2 <= p.body.size(); off += 2)
      units.push_back((u16)(p.body[off] | ((u16)p.body[off + 1] << 8)));
    while (!units.empty() && units.back() == 0)
      units.pop_back();
    if (units == expected_units_pad2 && p.body.size() == 16 + 24)
      matched_pad2 = true;
    if (units == expected_units_pad0 && p.body.size() == 16 + 20)
      matched_pad0 = true;
  }

  Par2Verifier uni_verifier(".");
  std::vector<Par2FileInfo> uni_infos;
  bool ok = (uni_count == 2) && matched_pad2 && matched_pad0
         && uni_verifier.AddPar2File(uni_idx, false) == eSuccess
         && uni_verifier.GetFileInfo(&uni_infos) && uni_infos.size() == 2
         && uni_verifier.Verify() == eSuccess;
  RemoveFiles(cleanup);
  if (!ok)
  {
    std::cerr << "UniFileN verification failed" << std::endl;
    return false;
  }

  // 7b. Zero-byte file: Par2Creator excludes empty files and rejects all-empty input.
  const std::string empty_file = "spec_empty.bin";
  const std::string nonempty_file = "spec_nonempty.bin";
  const std::string empty_base = "spec_empty_set";
  const std::string empty_idx = empty_base + ".par2";
  cleanup = {empty_file, nonempty_file, empty_idx, "spec_only_empty.par2"};
  if (!WriteBinaryFile(empty_file, {})
      || !WriteBinaryFile(nonempty_file, MakeBytes(515, 803)))
  {
    std::cerr << "failed writing zero-byte test input files" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  const Result all_empty_res = CreatePar2Set("spec_only_empty", {empty_file}, 512, 0);
  if (all_empty_res != eInvalidCommandLineArguments)
  {
    RemoveFiles(cleanup);
    std::cerr << "expected eInvalidCommandLineArguments for empty-only create, got "
              << all_empty_res << std::endl;
    return false;
  }

  if (CreatePar2Set(empty_base, {empty_file, nonempty_file}, 512, 0) != eSuccess)
  {
    RemoveFiles(cleanup);
    std::cerr << "mixed empty/non-empty create failed" << std::endl;
    return false;
  }

  Par2Verifier ev(".");
  std::vector<Par2FileInfo> ev_infos;
  ok = ev.AddPar2File(empty_idx, false) == eSuccess
    && ev.GetFileInfo(&ev_infos) && ev_infos.size() == 1
    && ev_infos[0].filename == nonempty_file;
  RemoveFiles(cleanup);
  if (!ok)
  {
    std::cerr << "empty file was not excluded by Par2Creator" << std::endl;
    return false;
  }

  // Hand-built PAR 2.0 set containing a zero-byte file (no IFSC, and also with
  // an empty 0-entry IFSC packet which VerificationPacket::Load rejects safely).
  const std::string z_par = "spec_zero_hand.par2";
  const std::string z_file = "spec_zero_hand.bin";
  const std::string z_data_file = "spec_zero_data.bin";
  const std::vector<u8> z_data = MakeBytes(1024, 804);
  cleanup = {z_par, z_file, z_data_file};
  if (!WriteBinaryFile(z_file, {}) || !WriteBinaryFile(z_data_file, z_data))
  {
    std::cerr << "failed writing hand-built zero-byte input files" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Digest dummy{};
  FileDescSpec dz = BuildFileDesc(dummy, z_file, {});
  FileDescSpec dd = BuildFileDesc(dummy, z_data_file, z_data);
  std::vector<Digest> z_ids = {dz.fileid, dd.fileid};
  std::sort(z_ids.begin(), z_ids.end(), DigestLessLe);
  const std::vector<u8> z_main = BuildMainBody(512, 2, z_ids);
  const Digest z_setid = RefMd5(z_main);

  std::vector<u8> z_stream;
  AppendVec(z_stream, BuildRawPacket(kTypeMain, z_setid, z_main));
  AppendVec(z_stream, BuildFileDesc(z_setid, z_file, {}).packet);
  AppendVec(z_stream, BuildIfscPacket(z_setid, dz.fileid, {}, 512)); // 0 entries (length == 80)
  AppendVec(z_stream, BuildFileDesc(z_setid, z_data_file, z_data).packet);
  AppendVec(z_stream, BuildIfscPacket(z_setid, dd.fileid, z_data, 512));
  if (!WriteBinaryFile(z_par, z_stream))
  {
    std::cerr << "failed writing hand-built zero-byte PAR2 file" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Par2Verifier zv(".");
  std::vector<u32> z_crcs;
  ok = zv.AddPar2File(z_par, false) == eSuccess
    && !zv.GetBlockChecksums(z_file, &z_crcs)
    && zv.GetBlockChecksums(z_data_file, &z_crcs) && z_crcs.size() == 2
    && zv.Verify() == eSuccess;
  RemoveFiles(cleanup);
  if (!ok)
  {
    std::cerr << "hand-built zero-byte file set verification failed" << std::endl;
    return false;
  }

  // 7c. Unknown optional packets placed before Main, between packets, and at end,
  //     plus UniFileN overriding an ASCII FileDesc name.
  const std::string unk_par = "spec_unknown.par2";
  const std::string ascii_name = "spec_ascii_base.bin";
  const std::string override_utf8 = "spec_alt_\xc3\xa9.bin";
  const std::vector<u16> override_utf16 = {
    's', 'p', 'e', 'c', '_', 'a', 'l', 't', '_', 0x00E9, '.', 'b', 'i', 'n'
  };
  const std::vector<u8> u_data = MakeBytes(1539, 805); // non-4-byte-aligned
  cleanup = {unk_par, override_utf8};
  if (!WriteBinaryFile(override_utf8, u_data))
  {
    std::cerr << "failed writing UniFileN override data file" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  FileDescSpec du = BuildFileDesc(dummy, ascii_name, u_data);
  const std::vector<u8> u_main = BuildMainBody(512, 1, {du.fileid});
  const Digest u_setid = RefMd5(u_main);
  const std::vector<u8> unk_payload = {'t', 'e', 's', 't', 'd', 'a', 't', 'a'};

  std::vector<u8> u_stream;
  // Unknown packet with a different setid BEFORE Main must not poison setid.
  Digest other_setid{};
  other_setid[0] = 0xEE;
  AppendVec(u_stream, BuildRawPacket(kTypeUnknown, other_setid, unk_payload));
  AppendVec(u_stream, BuildRawPacket(kTypeMain, u_setid, u_main));
  AppendVec(u_stream, BuildFileDesc(u_setid, ascii_name, u_data).packet);
  AppendVec(u_stream, BuildRawPacket(kTypeUnknown, u_setid, unk_payload));
  AppendVec(u_stream, BuildIfscPacket(u_setid, du.fileid, u_data, 512));
  AppendVec(u_stream, BuildUnicodeNamePacket(u_setid, du.fileid, override_utf16));
  AppendVec(u_stream, BuildRawPacket(kTypeUnknown, u_setid, unk_payload));
  if (!WriteBinaryFile(unk_par, u_stream))
  {
    std::cerr << "failed writing unknown optional packet PAR2 file" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Par2Verifier uv(".");
  std::vector<Par2FileInfo> u_infos;
  ok = uv.AddPar2File(unk_par, false) == eSuccess
    && uv.GetFileInfo(&u_infos) && u_infos.size() == 1
    && u_infos[0].filename == override_utf8
    && u_infos[0].blockcount == 4 // ceil(1539 / 512)
    && uv.Verify() == eSuccess;
  RemoveFiles(cleanup);
  if (!ok)
  {
    std::cerr << "unknown optional packet or UniFileN override failed" << std::endl;
    return false;
  }

  return true;
}

// 8. Malformed inputs: verify safe rejection/skipping with no crash.
bool TestMalformedInputs()
{
  const std::string data_file = "spec_mal_data.bin";
  const std::string data_file2 = "spec_mal_data2.bin";
  const std::vector<u8> c1 = MakeBytes(512, 901);
  const std::vector<u8> c2 = MakeBytes(512, 902);
  if (!WriteBinaryFile(data_file, c1) || !WriteBinaryFile(data_file2, c2))
  {
    std::cerr << "failed writing malformed test source files" << std::endl;
    RemoveFiles({data_file, data_file2});
    return false;
  }

  Digest dummy{};
  FileDescSpec d1 = BuildFileDesc(dummy, data_file, c1);
  FileDescSpec d2 = BuildFileDesc(dummy, data_file2, c2);
  std::vector<Digest> sorted_ids = {d1.fileid, d2.fileid};
  std::sort(sorted_ids.begin(), sorted_ids.end(), DigestLessLe);

  const std::vector<u8> main_body = BuildMainBody(512, 2, sorted_ids);
  const Digest setid = RefMd5(main_body);
  const std::vector<u8> good_main = BuildRawPacket(kTypeMain, setid, main_body);
  const std::vector<u8> good_d1 = BuildFileDesc(setid, data_file, c1).packet;
  const std::vector<u8> good_d2 = BuildFileDesc(setid, data_file2, c2).packet;
  const std::vector<u8> good_i1 = BuildIfscPacket(setid, d1.fileid, c1, 512);
  const std::vector<u8> good_i2 = BuildIfscPacket(setid, d2.fileid, c2, 512);

  auto good_set_stream = [&]() {
    std::vector<u8> s;
    AppendVec(s, good_main);
    AppendVec(s, good_d1);
    AppendVec(s, good_d2);
    AppendVec(s, good_i1);
    AppendVec(s, good_i2);
    return s;
  };

  auto check_verifies = [&](const std::string &tag, const std::vector<u8> &stream,
                            Result expected, bool expect_no_creator = false,
                            const std::function<bool(Par2Verifier &, Result, std::string &)> &extra = nullptr) -> bool {
    const std::string p = "spec_mal_" + tag + ".par2";
    if (!WriteBinaryFile(p, stream))
    {
      std::cerr << "failed writing malformed case \"" << tag << "\"" << std::endl;
      return false;
    }
    Par2Verifier v(".");
    const Result r = v.AddPar2File(p, false);
    const Result vr = (r == eSuccess) ? v.Verify() : r;
    Par2SetInfo info;
    const bool got_info = !expect_no_creator || v.GetSetInfo(&info);
    const bool creator_ok = !expect_no_creator
                         || (got_info && info.creator.empty());
    std::string detail;
    const bool extra_ok = !extra || extra(v, r, detail);
    RemoveFile(p);
    if (vr != expected || !creator_ok || !extra_ok)
    {
      std::cerr << "malformed case \"" << tag << "\" returned " << vr
                << ", expected " << expected;
      if (expect_no_creator)
        std::cerr << (got_info
          ? (info.creator.empty() ? " creator_empty=true" : " creator_empty=false")
          : " get_set_info=false");
      if (!detail.empty())
        std::cerr << " " << detail;
      std::cerr << std::endl;
      return false;
    }
    return true;
  };

  bool ok = true;

  // 8a. Bad magic before valid set: skipped, valid set still verifies.
  {
    std::vector<u8> bad = BuildCreatorPacket(setid, "badmagic");
    bad[0] = 'X';
    AppendVec(bad, good_set_stream());
    ok = ok && check_verifies("bad_magic", bad, eSuccess, true);
  }

  // 8b. Length not a multiple of 4 before valid set: recompute MD5 over the
  //     declared byte range so alignment validation is isolated from MD5 checks.
  {
    std::vector<u8> bad = BuildCreatorPacket(setid, "misaligned");
    const u64 declared_len = bad.size() - 2;
    WriteLe64(bad.data() + 8, declared_len);
    const Digest hash = RefMd5(bad.data() + 32, (size_t)(declared_len - 32));
    std::memcpy(bad.data() + 16, hash.data(), 16);
    AppendVec(bad, good_set_stream());
    ok = ok && check_verifies("len_mod4", bad, eSuccess, true);
  }

  // 8c. Length < 64 (0, 32, 63) before valid set: for lengths >= 32, recompute
  //     MD5 over the declared byte range so the length check is isolated from
  //     MD5 validation. Length 0 cannot have a matching MD5 because packet hash
  //     covers bytes [32 .. length).
  for (u64 short_len : {u64(0), u64(32), u64(63)})
  {
    std::vector<u8> bad = BuildCreatorPacket(setid, "short");
    WriteLe64(bad.data() + 8, short_len);
    if (short_len >= 32 && short_len <= bad.size())
    {
      const Digest hash = RefMd5(bad.data() + 32, (size_t)(short_len - 32));
      std::memcpy(bad.data() + 16, hash.data(), 16);
    }
    AppendVec(bad, good_set_stream());
    ok = ok && check_verifies("len_" + std::to_string(short_len), bad, eSuccess, true);
  }

  // 8d. Truncated Main packet at end: rejected with eInsufficientCriticalData.
  {
    std::vector<u8> trunc = good_main;
    trunc.resize(trunc.size() - 8);
    ok = ok && check_verifies("trunc_main", trunc, eInsufficientCriticalData);
  }

  // 8e. Truncated IFSC packet appended after complete Main/FileDesc/other IFSC:
  //     truncated IFSC is discarded while file 2 still verifies via whole-file hash.
  {
    std::vector<u8> s;
    AppendVec(s, good_main);
    AppendVec(s, good_d1);
    AppendVec(s, good_d2);
    AppendVec(s, good_i1);
    std::vector<u8> trunc = good_i2;
    trunc.resize(trunc.size() - 4);
    AppendVec(s, trunc);
    ok = ok && check_verifies("trunc_ifsc", s, eSuccess, false,
      [&](Par2Verifier &v, Result r, std::string &detail) -> bool {
        std::vector<u32> crcs1;
        std::vector<u32> crcs2;
        const bool case_ok = (r == eSuccess)
                          && v.GetBlockChecksums(data_file, &crcs1) && (crcs1.size() == 1)
                          && !v.GetBlockChecksums(data_file2, &crcs2);
        if (!case_ok)
          detail = "crcs1=" + std::to_string(crcs1.size()) + " crcs2=" + std::to_string(crcs2.size());
        return case_ok;
      });
  }

  // 8f. Wrong packet hash on a FileDesc packet: that FileDesc is skipped,
  //     leaving the remaining FileDesc intact and reporting ecFileDescriptionMissing.
  {
    std::vector<u8> s;
    AppendVec(s, good_main);
    std::vector<u8> bad_d1 = good_d1;
    bad_d1[20] ^= 0x01u;
    AppendVec(s, bad_d1);
    AppendVec(s, good_d2);
    AppendVec(s, good_i1);
    AppendVec(s, good_i2);
    ok = ok && check_verifies("bad_hash_desc", s, eFileIOError, false,
      [&](Par2Verifier &v, Result r, std::string &detail) -> bool {
        std::vector<Par2FileInfo> infos;
        Par2Error verr;
        const bool case_ok = (r == eSuccess)
                          && v.GetLastError(&verr) && (verr.code == ecFileDescriptionMissing)
                          && v.GetFileInfo(&infos) && (infos.size() == 1)
                          && (infos[0].filename == data_file2);
        if (!case_ok)
          detail = "err=" + std::to_string(verr.code) + " files=" + std::to_string(infos.size());
        return case_ok;
      });
  }

  // 8g. Wrong packet hash on a preceding Creator packet: skipped, valid set verifies.
  {
    std::vector<u8> s = BuildCreatorPacket(setid, "corrupt");
    s.back() ^= 0x80u;
    AppendVec(s, good_set_stream());
    ok = ok && check_verifies("bad_hash_prefix", s, eSuccess, true);
  }

  // 8h. Mismatched Set ID:
  //     - After valid Main packet: ignored, real set verifies cleanly.
  //     - Before valid Main packet: Par2Repairer::AddPacketFile locks onto the
  //       first valid packet's setid, so the subsequent Main packet is ignored.
  {
    Digest wrong_setid = setid;
    wrong_setid[0] ^= 0xFFu;
    std::vector<u8> after = good_set_stream();
    AppendVec(after, BuildCreatorPacket(wrong_setid, "other-set"));
    ok = ok && check_verifies("mismatched_setid_after", after, eSuccess, true);

    std::vector<u8> before = BuildCreatorPacket(wrong_setid, "other-set");
    AppendVec(before, good_set_stream());
    ok = ok && check_verifies("mismatched_setid_before", before, eInsufficientCriticalData);
  }

  // 8i. Duplicate File IDs in Main packet: MainPacket::Load accepts duplicates,
  //     CreateSourceFileList appends the shared source file entry twice, and
  //     VerifySourceFiles deterministically detects the duplicate target path
  //     via diskFileMap.Insert (eFileIOError with ecDuplicateSourceFile).
  {
    const std::vector<u8> dup_main_body = BuildMainBody(512, 2, {d1.fileid, d1.fileid});
    const Digest dup_setid = RefMd5(dup_main_body);
    std::vector<u8> s;
    AppendVec(s, BuildRawPacket(kTypeMain, dup_setid, dup_main_body));
    AppendVec(s, BuildFileDesc(dup_setid, data_file, c1).packet);
    AppendVec(s, BuildIfscPacket(dup_setid, d1.fileid, c1, 512));
    ok = ok && check_verifies("dup_ids", s, eFileIOError, false,
      [&](Par2Verifier &v, Result r, std::string &detail) -> bool {
        Par2Error verr;
        const bool case_ok = (r == eSuccess)
                          && v.GetLastError(&verr)
                          && (verr.code == ecDuplicateSourceFile);
        if (!case_ok)
          detail = "add=" + std::to_string(r) + " err=" + std::to_string(verr.code);
        return case_ok;
      });
  }

  // 8j. Unsorted File IDs in Main packet (reversed from spec-correct LE order):
  //     must not crash.
  {
    std::vector<Digest> reversed = {sorted_ids[1], sorted_ids[0]};
    if (!DigestLessLe(reversed[1], reversed[0]) || DigestLessLe(reversed[0], reversed[1]))
    {
      std::cerr << "malformed case \"unsorted_ids\" did not reverse little-endian order" << std::endl;
      ok = false;
    }
    const std::vector<u8> rev_main_body = BuildMainBody(512, 2, reversed);
    const Digest rev_setid = RefMd5(rev_main_body);
    std::vector<u8> s;
    AppendVec(s, BuildRawPacket(kTypeMain, rev_setid, rev_main_body));
    AppendVec(s, BuildFileDesc(rev_setid, data_file, c1).packet);
    AppendVec(s, BuildFileDesc(rev_setid, data_file2, c2).packet);
    AppendVec(s, BuildIfscPacket(rev_setid, d1.fileid, c1, 512));
    AppendVec(s, BuildIfscPacket(rev_setid, d2.fileid, c2, 512));
    // MainPacket::Load does not enforce sorted File ID order; ensure no crash and valid verify.
    ok = ok && check_verifies("unsorted_ids", s, eSuccess);
  }

  RemoveFiles({data_file, data_file2});
  return ok;
}

// 9. Differential CRC32 check filling a gap in crc_test.cpp:
//    compare dispatched CRCUpdateBlock (accelerated when supported) against the
//    independent bitwise reference with non-zero initial CRCs, multi-chunk
//    streaming across SIMD fold thresholds (64 and 128 bytes), and zero-byte
//    extension CRCUpdateBlock(crc, length).
bool TestCrc32Differential()
{
  const std::vector<u8> buf = MakeBytes(1050, 999);
  const u32 seeds[] = {0x00000000u, 0xFFFFFFFFu, 0x12345678u, 0xA5A55A5Au};
  const size_t lengths[] = {0, 1, 3, 4, 15, 16, 63, 64, 65, 127, 128, 129, 255, 256, 513, 1024};

  for (u32 seed : seeds)
  {
    for (size_t offset = 0; offset < 16; ++offset)
    {
      for (size_t len : lengths)
      {
        const u32 got = CRCUpdateBlock(seed, len, buf.data() + offset);
        const u32 ref = RefCrc32Update(seed, buf.data() + offset, len);
        if (got != ref)
        {
          std::cerr << "CRCUpdateBlock mismatch seed=" << std::hex << seed
                    << " offset=" << std::dec << offset << " len=" << len
                    << " got=" << std::hex << got << " ref=" << ref << std::dec << std::endl;
          return false;
        }
      }
    }
  }

  // Multi-chunk streaming across thresholds.
  const size_t chunks[] = {1, 63, 64, 1, 127, 128, 17, 256, 33, 360};
  u32 stream_got = 0x13579BDFu;
  u32 stream_ref = stream_got;
  size_t off = 0;
  for (size_t n : chunks)
  {
    stream_got = CRCUpdateBlock(stream_got, n, buf.data() + off);
    stream_ref = RefCrc32Update(stream_ref, buf.data() + off, n);
    off += n;
  }
  if (stream_got != stream_ref)
  {
    std::cerr << "streaming CRCUpdateBlock mismatch" << std::endl;
    return false;
  }

  // Zero-byte extension against reference on zero-filled buffer.
  const std::vector<u8> zeros(1025, 0);
  for (u32 seed : seeds)
  {
    for (size_t len : {size_t(0), size_t(1), size_t(3), size_t(4), size_t(63),
                       size_t(64), size_t(127), size_t(128), size_t(1025)})
    {
      const u32 got = CRCUpdateBlock(seed, (u64)len);
      const u32 ref = RefCrc32Update(seed, zeros.data(), len);
      if (got != ref)
      {
        std::cerr << "CRCUpdateBlock zero-extend mismatch seed=" << std::hex << seed
                  << " len=" << std::dec << len << std::endl;
        return false;
      }
    }
  }

  return true;
}

struct WarningCapture : public Par2Observer
{
  std::vector<Par2Warning> warnings;

  void OnWarning(const Par2Warning &warning) override
  {
    warnings.push_back(warning);
  }
};

bool HasDotDotWarning(const std::vector<Par2Warning> &warnings)
{
  for (const Par2Warning &w : warnings)
  {
    if (w.message.find("..") != std::string::npos)
      return true;
  }
  return false;
}

bool HasBareDotDotSegment(const std::string &path)
{
  size_t start = 0;
  while (start <= path.size())
  {
    size_t end = start;
    while (end < path.size() && path[end] != '/' && path[end] != '\\')
      ++end;
    if (path.substr(start, end - start) == "..")
      return true;
    if (end == path.size())
      break;
    start = end + 1;
  }
  return false;
}

bool FillPacketHeader(const std::vector<u8> &raw, PACKET_HEADER &header)
{
  if (raw.size() < sizeof(PACKET_HEADER))
    return false;
  std::memcpy(&header, raw.data(), sizeof(PACKET_HEADER));
  return true;
}

std::vector<u8> BuildRecoveryPacket(const Digest &setid, u32 exponent, const std::vector<u8> &data)
{
  std::vector<u8> body;
  AppendLe32(body, exponent);
  AppendVec(body, data);
  return BuildRawPacket(kTypeRecvSlic, setid, body);
}

std::vector<u8> BuildRawFileDescPacket(const Digest &setid, const Digest &fileid,
                                       const Digest &hashfull, const Digest &hash16k,
                                       u64 filelen, const std::vector<u8> &name_bytes)
{
  std::vector<u8> body;
  AppendBytes(body, fileid.data(), 16);
  AppendBytes(body, hashfull.data(), 16);
  AppendBytes(body, hash16k.data(), 16);
  AppendLe64(body, filelen);
  AppendVec(body, name_bytes);
  return BuildRawPacket(kTypeFileDesc, setid, body);
}

std::vector<u8> BuildRawUnicodeNamePacket(const Digest &setid, const Digest &fileid,
                                          const std::vector<u8> &name_bytes)
{
  std::vector<u8> body;
  AppendBytes(body, fileid.data(), 16);
  AppendVec(body, name_bytes);
  return BuildRawPacket(kTypeUniFileN, setid, body);
}

// 10. Recovery Slice exponent >= 65536 must be rejected cleanly end-to-end.
bool TestRecoveryExponentOutOfRange()
{
  const std::string src = "spec_exp_src.bin";
  const std::string par = "spec_exp_oob.par2";
  const std::vector<u8> orig = MakeBytes(8, 1101);
  std::vector<u8> damaged = orig;
  damaged[0] ^= 0xFFu;

  std::vector<std::string> cleanup = {src, par};
  if (!WriteBinaryFile(src, damaged))
  {
    std::cerr << "failed writing damaged source file for exponent test" << std::endl;
    return false;
  }

  Digest dummy{};
  const FileDescSpec desc = BuildFileDesc(dummy, src, orig);
  const std::vector<u8> main_body = BuildMainBody(4, 1, {desc.fileid});
  const Digest setid = RefMd5(main_body);

  const std::vector<u8> recovery_data = {0x11, 0x22, 0x33, 0x44};
  std::vector<u8> stream;
  AppendVec(stream, BuildRawPacket(kTypeMain, setid, main_body));
  AppendVec(stream, BuildFileDesc(setid, src, orig).packet);
  AppendVec(stream, BuildIfscPacket(setid, desc.fileid, orig, 4));
  AppendVec(stream, BuildRecoveryPacket(setid, 65536u, recovery_data));

  if (!WriteBinaryFile(par, stream))
  {
    std::cerr << "failed writing PAR2 file for exponent test" << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  Par2Verifier verifier(".");
  const Result add_res = verifier.AddPar2File(par, true);
  if (add_res != eSuccess)
  {
    std::cerr << "AddPar2File failed unexpectedly for exponent=65536: " << add_res << std::endl;
    RemoveFiles(cleanup);
    return false;
  }

  const Result verify_res = verifier.Verify();
  Result repair_res = eSuccess;
  bool ok = true;
  if (verify_res == eRepairPossible)
  {
    repair_res = verifier.Repair();
    std::cerr << "exponent=65536 was accepted: Verify()=" << verify_res
              << " Repair()=" << repair_res << std::endl;
    ok = false;
  }
  else if (verify_res != eRepairNotPossible)
  {
    std::cerr << "unexpected Verify() result for exponent=65536: " << verify_res << std::endl;
    ok = false;
  }

  for (const std::string &backup : verifier.GetBackupFiles())
    RemoveFile(backup);
  RemoveFiles(cleanup);
  return ok;
}

// 11. Bare ".." path segments must be escaped and warned about.
bool TestFilenameDotDotEscaping()
{
  const std::vector<std::string> inputs = {"..", "dir/..", "dir\\.."};
  bool ok = true;

  for (const std::string &input : inputs)
  {
    {
      WarningCapture obs;
      ErrorLog log;
      log.SetObserver(&obs);
      const std::string local = DescriptionPacket::TranslateFilenameFromPar2ToLocal(input, &log);
      if (HasBareDotDotSegment(local) || !HasDotDotWarning(obs.warnings))
      {
        std::cerr << "TranslateFilenameFromPar2ToLocal(\"" << input << "\") -> \""
                  << local << "\" dotdot_warning="
                  << (HasDotDotWarning(obs.warnings) ? "true" : "false")
                  << " warning_count=" << obs.warnings.size() << std::endl;
        ok = false;
      }
    }

    {
      WarningCapture obs;
      ErrorLog log;
      log.SetObserver(&obs);
      const std::string par2_name = DescriptionPacket::TranslateFilenameFromLocalToPar2(input, &log);
      if (!HasDotDotWarning(obs.warnings))
      {
        std::cerr << "TranslateFilenameFromLocalToPar2(\"" << input << "\") -> \""
                  << par2_name << "\" dotdot_warning=false"
                  << " warning_count=" << obs.warnings.size() << std::endl;
        ok = false;
      }
    }

    {
      DescriptionPacket *desc = new DescriptionPacket;
      if (!desc->Create(input, 4))
      {
        delete desc;
        std::cerr << "DescriptionPacket::Create(\"" << input << "\", 4) failed" << std::endl;
        ok = false;
        continue;
      }
      Par2RepairerSourceFile sf(desc, 0);
      FilenameMatcher matcher;
      WarningCapture obs;
      ErrorLog log;
      log.SetObserver(&obs);
      sf.ComputeTargetFileName("", matcher, &log);
      const std::string target = sf.TargetFileName();
      if (HasBareDotDotSegment(target) || !HasDotDotWarning(obs.warnings))
      {
        std::cerr << "ComputeTargetFileName(\"" << input << "\") -> \""
                  << target << "\" dotdot_warning="
                  << (HasDotDotWarning(obs.warnings) ? "true" : "false")
                  << " warning_count=" << obs.warnings.size() << std::endl;
        ok = false;
      }
    }
  }

  return ok;
}

// 12. DescriptionPacket::Load must reject all-zero and embedded-NUL names, and
//     DescriptionPacket::Create("", 0) must return false.
bool TestDescriptionPacketInvalidNames()
{
  const std::string path = "spec_desc_invalid.par2";
  const Digest setid = RefMd5("spec_desc_invalid");
  const Digest empty_md5 = RefMd5("");
  const Digest fileid = RefMd5("spec_desc_file");
  bool ok = true;

  auto check_load_rejected = [&](const std::string &label, const std::vector<u8> &name_bytes) {
    const std::vector<u8> raw = BuildRawFileDescPacket(setid, fileid, empty_md5, empty_md5, 0, name_bytes);
    if (!WriteBinaryFile(path, raw))
    {
      std::cerr << "failed writing DescriptionPacket case \"" << label << "\"" << std::endl;
      ok = false;
      return;
    }
    DiskFile df;
    PACKET_HEADER hdr;
    if (!df.Open(path) || !FillPacketHeader(raw, hdr))
    {
      df.Close();
      RemoveFile(path);
      std::cerr << "failed opening DescriptionPacket case \"" << label << "\"" << std::endl;
      ok = false;
      return;
    }
    DescriptionPacket pkt;
    const bool loaded = pkt.Load(&df, 0, hdr);
    df.Close();
    RemoveFile(path);
    if (loaded)
    {
      std::cerr << "DescriptionPacket::Load unexpectedly accepted " << label
                << " (len=" << raw.size() << ")" << std::endl;
      ok = false;
    }
  };

  check_load_rejected("all-zero name", {0, 0, 0, 0});
  check_load_rejected("embedded-NUL name", {'a', 0, 'b', 0});

  DescriptionPacket created;
  if (created.Create("", 0))
  {
    const size_t len = created.PacketLength();
    bool roundtrip_loaded = false;
    const std::string rt_path = "spec_desc_empty_rt.par2";
    DiskFile out;
    if (out.Create(rt_path, len))
    {
      if (created.WritePacket(out, 0) && out.Close())
      {
        std::vector<u8> bytes;
        PACKET_HEADER hdr;
        DiskFile in;
        if (ReadBinaryFile(rt_path, bytes) && FillPacketHeader(bytes, hdr) && in.Open(rt_path))
        {
          DescriptionPacket loaded;
          roundtrip_loaded = loaded.Load(&in, 0, hdr);
          in.Close();
        }
      }
      else
      {
        out.Close();
      }
    }
    RemoveFile(rt_path);
    std::cerr << "DescriptionPacket::Create(\"\", 0) unexpectedly returned true"
              << " (len=" << len << ", load_roundtrip="
              << (roundtrip_loaded ? "true" : "false") << ")" << std::endl;
    ok = false;
  }

  return ok;
}

// 13. UnicodeFilenamePacket::Create must reject embedded and trailing NUL bytes.
bool TestUnicodeFilenamePacketNulBytes()
{
  const struct Case
  {
    const char *label;
    std::string input;
  } cases[] = {
    {"embedded NUL", std::string("a\0b", 3)},
    {"trailing NUL", std::string("a\0", 2)},
    {"single NUL", std::string("\0", 1)}
  };

  const std::string rt_path = "spec_uni_nul_rt.par2";
  const Digest setid = RefMd5("spec_uni_nul");
  MD5Hash setid_hash;
  std::memcpy(setid_hash.hash, setid.data(), 16);
  std::unique_ptr<MD5Stream> md5(NewMD5Stream(Backends()));
  bool ok = true;

  for (const Case &c : cases)
  {
    UnicodeFilenamePacket pkt;
    if (pkt.Create(c.input))
    {
      pkt.FinishPacket(setid_hash, *md5);
      std::string loaded_name;
      bool loaded_ok = false;
      DiskFile out;
      if (out.Create(rt_path, pkt.PacketLength()))
      {
        if (pkt.WritePacket(out, 0) && out.Close())
        {
          std::vector<u8> bytes;
          PACKET_HEADER hdr;
          DiskFile in;
          if (ReadBinaryFile(rt_path, bytes) && FillPacketHeader(bytes, hdr) && in.Open(rt_path))
          {
            UnicodeFilenamePacket loaded;
            loaded_ok = loaded.Load(&in, 0, hdr);
            if (loaded_ok)
              loaded_name = loaded.FileName();
            in.Close();
          }
        }
        else
        {
          out.Close();
        }
      }
      RemoveFile(rt_path);
      std::cerr << "UnicodeFilenamePacket::Create unexpectedly accepted " << c.label
                << " (load_ok=" << (loaded_ok ? "true" : "false")
                << ", loaded_len=" << loaded_name.size() << ")" << std::endl;
      ok = false;
    }
  }

  return ok;
}

// 14. Direct Load() must enforce header.length % 4 == 0, matching PacketReader/Par2Verifier.
bool TestDirectLoadAlignmentChecks()
{
  const std::string src = "spec_align_src.bin";
  const std::string bad_path = "spec_align_bad.par2";
  const std::string e2e_path = "spec_align_e2e.par2";
  const std::vector<u8> content = MakeBytes(512, 1401);
  std::vector<std::string> cleanup = {src, bad_path, e2e_path};

  if (!WriteBinaryFile(src, content))
  {
    std::cerr << "failed writing source file for alignment test" << std::endl;
    return false;
  }

  Digest dummy{};
  const FileDescSpec desc = BuildFileDesc(dummy, src, content);
  const std::vector<u8> main_body = BuildMainBody(512, 1, {desc.fileid});
  const Digest setid = RefMd5(main_body);
  const Digest empty_md5 = RefMd5("");

  auto good_set_stream = [&]() {
    std::vector<u8> s;
    AppendVec(s, BuildRawPacket(kTypeMain, setid, main_body));
    AppendVec(s, BuildFileDesc(setid, src, content).packet);
    AppendVec(s, BuildIfscPacket(setid, desc.fileid, content, 512));
    return s;
  };

  struct Case
  {
    const char *label;
    std::vector<u8> packet;
    std::function<bool(DiskFile &, PACKET_HEADER &)> direct_load;
  };

  const std::vector<Case> cases = {
    {"UnicodeFilenamePacket len 83",
     BuildRawUnicodeNamePacket(setid, desc.fileid, {'a', 0, 0xFF}),
     [](DiskFile &df, PACKET_HEADER &h) { UnicodeFilenamePacket p; return p.Load(&df, 0, h); }},
    {"UnicodeFilenamePacket len 81",
     BuildRawUnicodeNamePacket(setid, desc.fileid, {'a'}),
     [](DiskFile &df, PACKET_HEADER &h) { UnicodeFilenamePacket p; return p.Load(&df, 0, h); }},
    {"DescriptionPacket len 121",
     BuildRawFileDescPacket(setid, desc.fileid, empty_md5, empty_md5, 0, {'a'}),
     [](DiskFile &df, PACKET_HEADER &h) { DescriptionPacket p; return p.Load(&df, 0, h); }},
    {"DescriptionPacket len 123",
     BuildRawFileDescPacket(setid, desc.fileid, empty_md5, empty_md5, 0, {'a', 'b', 'c'}),
     [](DiskFile &df, PACKET_HEADER &h) { DescriptionPacket p; return p.Load(&df, 0, h); }},
    {"CreatorPacket len 65",
     BuildRawPacket(kTypeCreator, setid, {'a'}),
     [](DiskFile &df, PACKET_HEADER &h) { CreatorPacket p; return p.Load(&df, 0, h); }},
    {"CreatorPacket len 67",
     BuildRawPacket(kTypeCreator, setid, {'a', 'b', 'c'}),
     [](DiskFile &df, PACKET_HEADER &h) { CreatorPacket p; return p.Load(&df, 0, h); }},
    {"RecoveryPacket len 69",
     BuildRecoveryPacket(setid, 0, {0x42}),
     [](DiskFile &df, PACKET_HEADER &h) { RecoveryPacket p; return p.Load(&df, 0, h); }},
    {"RecoveryPacket len 71",
     BuildRecoveryPacket(setid, 0, {0x42, 0x43, 0x44}),
     [](DiskFile &df, PACKET_HEADER &h) { RecoveryPacket p; return p.Load(&df, 0, h); }}
  };

  bool ok = true;
  const Backends backends;
  std::atomic<bool> cancelled(false);
  ProgressMeter<u64> progress(0, phLoading);

  for (const Case &c : cases)
  {
    if ((c.packet.size() % 4) == 0)
    {
      std::cerr << "alignment test setup error: " << c.label
                << " has aligned length " << c.packet.size() << std::endl;
      ok = false;
      continue;
    }

    if (!WriteBinaryFile(bad_path, c.packet))
    {
      std::cerr << "failed writing alignment case: " << c.label << std::endl;
      ok = false;
      continue;
    }

    DiskFile df;
    PACKET_HEADER hdr;
    if (!df.Open(bad_path) || !FillPacketHeader(c.packet, hdr))
    {
      df.Close();
      std::cerr << "failed opening alignment case: " << c.label << std::endl;
      ok = false;
      continue;
    }

    const bool direct_loaded = c.direct_load(df, hdr);
    const PacketReadSettings read_settings = {backends, 0, 65536, cancelled, progress};
    const PacketsRead pr = ReadPackets(df, read_settings);
    df.Close();

    if (direct_loaded)
    {
      std::cerr << "direct Load() unexpectedly accepted " << c.label << std::endl;
      ok = false;
    }
    if (!pr.packets.empty() || pr.ending != PacketsRead::atend)
    {
      std::cerr << "ReadPackets unexpectedly accepted " << c.label
                << " (packets=" << pr.packets.size() << ")" << std::endl;
      ok = false;
    }

    std::vector<u8> e2e = c.packet;
    AppendVec(e2e, good_set_stream());
    if (!WriteBinaryFile(e2e_path, e2e))
    {
      std::cerr << "failed writing e2e alignment case: " << c.label << std::endl;
      ok = false;
      continue;
    }

    Par2Verifier v(".");
    Par2SetInfo info;
    std::vector<Par2FileInfo> finfos;
    const Result add_res = v.AddPar2File(e2e_path, false);
    const Result ver_res = (add_res == eSuccess) ? v.Verify() : add_res;
    const bool e2e_ok = (ver_res == eSuccess)
                     && v.GetSetInfo(&info)
                     && info.creator.empty()
                     && info.recoveryblockcount == 0
                     && v.GetFileInfo(&finfos)
                     && finfos.size() == 1
                     && finfos[0].filename == src;
    if (!e2e_ok)
    {
      std::cerr << "Par2Verifier failed to reject/skip " << c.label
                << " (verify=" << ver_res << ")" << std::endl;
      ok = false;
    }
  }

  RemoveFiles(cleanup);
  return ok;
}

// 15. Duplicate File IDs in MainPacket with missing target file must not crash Repair().
bool TestDuplicateFileIdRepairCrash()
{
  const u64 slice_size = 512;
  TempDirGuard dir("spec_dup_repair_tmp");
  const std::string src_name = "dup.bin";
  const std::string par_path = TempDirGuard::Join(dir.path, "dup.par2");

  const std::vector<u8> content = MakeBytes((size_t)slice_size, 1501);
  Digest dummy{};
  const FileDescSpec desc = BuildFileDesc(dummy, src_name, content);
  const std::vector<u8> main_body = BuildMainBody(slice_size, 2, {desc.fileid, desc.fileid});
  const Digest setid = RefMd5(main_body);

  std::vector<u8> stream;
  AppendVec(stream, BuildRawPacket(kTypeMain, setid, main_body));
  AppendVec(stream, BuildFileDesc(setid, src_name, content).packet);
  AppendVec(stream, BuildIfscPacket(setid, desc.fileid, content, slice_size));
  AppendVec(stream, BuildRecoveryPacket(setid, 0, MakeBytes((size_t)slice_size, 1502)));
  AppendVec(stream, BuildRecoveryPacket(setid, 1, MakeBytes((size_t)slice_size, 1503)));

  if (!WriteBinaryFile(par_path, stream))
  {
    std::cerr << "failed writing duplicate File ID PAR2 file" << std::endl;
    return false;
  }

  auto run_repair = [&]() -> int {
    Par2Verifier verifier(dir.path);
    const Result add_res = verifier.AddPar2File(par_path, false);
    if (add_res != eSuccess)
      return 0;

    const Result verify_res = verifier.Verify();
    if (verify_res != eRepairPossible)
    {
      std::cerr << "duplicate File ID Verify() returned " << verify_res << std::endl;
      return 0;
    }

    const Result repair_res = verifier.Repair();
    std::cerr << "duplicate File ID Repair() returned " << repair_res << " without crashing" << std::endl;
    return 0;
  };

#ifndef _WIN32
  std::cout.flush();
  std::cerr.flush();
  const pid_t pid = fork();
  if (pid < 0)
  {
    std::cerr << "fork() failed in duplicate_fileid_repair_crash" << std::endl;
    return false;
  }
  if (pid == 0)
  {
    const int rc = run_repair();
    std::cout.flush();
    std::cerr.flush();
    _exit(rc);
  }

  int status = 0;
  while (waitpid(pid, &status, 0) < 0)
  {
    if (errno != EINTR)
    {
      std::cerr << "waitpid() failed in duplicate_fileid_repair_crash" << std::endl;
      return false;
    }
  }

  if (WIFSIGNALED(status))
  {
    std::cerr << "duplicate File ID Repair() crashed with signal " << WTERMSIG(status) << std::endl;
    return false;
  }
  if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
  {
    std::cerr << "duplicate File ID Repair() child exited abnormally (status=" << status << ")" << std::endl;
    return false;
  }
  return true;
#else
  return run_repair() == 0;
#endif
}

// 16. Missing DescriptionPacket for f0.bin must not cause VerifyFile("f1.bin")
//     to report eRepairPossible or Repair(false) to write silently corrupted output.
bool TestMissingDescPacketCorruptsOutput()
{
  const u64 slice_size = 512;
  const size_t file_size = 1024;
  TempDirGuard dir("spec_missing_desc_tmp");
  const std::string f0_name = "f0.bin";
  const std::string f1_name = "f1.bin";
  const std::string f0_path = TempDirGuard::Join(dir.path, f0_name);
  const std::string f1_path = TempDirGuard::Join(dir.path, f1_name);
  const std::string base_path = TempDirGuard::Join(dir.path, "set");
  const std::string idx_path = base_path + ".par2";
  const std::string vol_path = base_path + ".vol0+1.par2";
  const std::string stripped_path = TempDirGuard::Join(dir.path, "stripped.par2");

  // Choose deterministic contents so f0.bin sorts before f1.bin by little-endian File ID.
  std::vector<u8> f0_data;
  std::vector<u8> f1_data;
  Digest f0_id{};
  bool ordered = false;
  for (u32 seed = 1600; seed < 1700; ++seed)
  {
    std::vector<u8> cand0 = MakeBytes(file_size, seed);
    std::vector<u8> cand1 = MakeBytes(file_size, seed + 10000);
    Digest dummy{};
    const FileDescSpec d0 = BuildFileDesc(dummy, f0_name, cand0);
    const FileDescSpec d1 = BuildFileDesc(dummy, f1_name, cand1);
    if (DigestLessLe(d0.fileid, d1.fileid))
    {
      f0_data = std::move(cand0);
      f1_data = std::move(cand1);
      f0_id = d0.fileid;
      ordered = true;
      break;
    }
  }
  if (!ordered)
  {
    std::cerr << "failed finding deterministic seeds with f0.bin < f1.bin" << std::endl;
    return false;
  }

  if (!WriteBinaryFile(f0_path, f0_data) || !WriteBinaryFile(f1_path, f1_data))
  {
    std::cerr << "failed writing source files for missing_desc_packet_corrupts_output" << std::endl;
    return false;
  }

  {
    Par2Creator creator(dir.path);
    creator.SetSourceFiles({f0_path, f1_path});
    creator.SetBlockSize(slice_size);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    if (creator.Create(base_path) != eSuccess)
    {
      std::cerr << "failed creating PAR2 set for missing_desc_packet_corrupts_output" << std::endl;
      return false;
    }
  }

  std::vector<u8> idx_bytes;
  std::vector<u8> vol_bytes;
  std::vector<ParsedPacket> idx_pkts;
  std::vector<ParsedPacket> vol_pkts;
  std::string err;
  if (!ReadBinaryFile(idx_path, idx_bytes) || !ReadBinaryFile(vol_path, vol_bytes)
      || !ParseAllPackets(idx_bytes, idx_pkts, err)
      || !ParseAllPackets(vol_bytes, vol_pkts, err))
  {
    std::cerr << "failed parsing generated PAR2 files: " << err << std::endl;
    return false;
  }

  std::vector<u8> stripped;
  bool stripped_f0_desc = false;
  size_t recv_count = 0;
  for (const ParsedPacket &p : idx_pkts)
  {
    if (p.type == kTypeFileDesc && p.body.size() >= 16
        && std::memcmp(p.body.data(), f0_id.data(), 16) == 0)
    {
      stripped_f0_desc = true;
      continue;
    }
    AppendBytes(stripped, idx_bytes.data() + p.offset, (size_t)p.length);
  }
  for (const ParsedPacket &p : vol_pkts)
  {
    if (p.type == kTypeRecvSlic)
    {
      AppendBytes(stripped, vol_bytes.data() + p.offset, (size_t)p.length);
      ++recv_count;
    }
  }

  if (!stripped_f0_desc || recv_count != 1)
  {
    std::cerr << "setup error: stripped_f0_desc=" << (stripped_f0_desc ? "true" : "false")
              << " recv_count=" << recv_count << std::endl;
    return false;
  }

  RemoveFile(idx_path);
  RemoveFile(vol_path);
  if (!WriteBinaryFile(stripped_path, stripped))
  {
    std::cerr << "failed writing stripped PAR2 file" << std::endl;
    return false;
  }

  // Corrupt block 1 (bytes [512, 1024)) of f1.bin.
  std::vector<u8> damaged = f1_data;
  damaged[(size_t)slice_size] ^= 0xFFu;
  if (!WriteBinaryFile(f1_path, damaged))
  {
    std::cerr << "failed writing corrupted f1.bin" << std::endl;
    return false;
  }

  Par2Verifier verifier(dir.path);
  const Result add_res = verifier.AddPar2File(stripped_path, false);
  if (add_res != eSuccess)
  {
    std::cerr << "AddPar2File failed unexpectedly for stripped PAR2 set: " << add_res << std::endl;
    return false;
  }

  const Result verify_res = verifier.VerifyFile(f1_path);
  Result repair_res = eSuccess;
  bool output_matches = false;
  bool repair_ran = false;
  if (verify_res == eRepairPossible)
  {
    repair_ran = true;
    repair_res = verifier.Repair(false);
    std::vector<u8> after;
    if (ReadBinaryFile(f1_path, after))
      output_matches = (after == f1_data);
  }

  if (verify_res == eRepairPossible)
  {
    std::cerr << "missing DescriptionPacket for f0.bin: VerifyFile(f1.bin) returned eRepairPossible"
              << " repair_ran=" << (repair_ran ? "true" : "false")
              << " repair_res=" << repair_res
              << " output_matches_original=" << (output_matches ? "true" : "false")
              << std::endl;
    return false;
  }

  if (repair_ran && repair_res == eSuccess && !output_matches)
  {
    std::cerr << "missing DescriptionPacket for f0.bin: Repair(false) returned eSuccess with corrupted f1.bin"
              << std::endl;
    return false;
  }

  return true;
}

// 17. Directory names ending in ".." (not bare ".." segments) must not be
//     mangled or warned about, and must round-trip through create + verify.
bool TestFilenameDotDotFalsePositive()
{
  bool ok = true;
  const std::vector<std::string> inputs = {"foo../data.bin", ".../data.bin"};
  for (const std::string &input : inputs)
  {
    WarningCapture obs;
    ErrorLog log;
    log.SetObserver(&obs);
    const std::string local = DescriptionPacket::TranslateFilenameFromPar2ToLocal(input, &log);
    if (local != input || !obs.warnings.empty())
    {
      std::cerr << "TranslateFilenameFromPar2ToLocal(\"" << input << "\") -> \""
                << local << "\" warning_count=" << obs.warnings.size() << std::endl;
      ok = false;
    }
  }

  TempDirGuard dir("spec_dotdot_fp_tmp");
  const std::string rel_src = std::string("foo..") + PATHSEP + "data.bin";
  const std::string src_path = TempDirGuard::Join(dir.path, rel_src);
  const std::string base_path = TempDirGuard::Join(dir.path, "set");
  const std::string idx_path = base_path + ".par2";

  DiskFile mk;
  if (!mk.CreateParentDirectory(src_path) || !WriteBinaryFile(src_path, MakeBytes(512, 1901)))
  {
    std::cerr << "failed creating source file for filename_dotdot_false_positive" << std::endl;
    return false;
  }

  {
    Par2Creator creator(dir.path);
    creator.SetSourceFiles({src_path});
    creator.SetBlockSize(512);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    const Result create_res = creator.Create(base_path);
    if (create_res != eSuccess)
    {
      std::cerr << "Par2Creator::Create failed for foo../data.bin: " << create_res << std::endl;
      return false;
    }
  }

  Par2Verifier verifier(dir.path);
  const Result add_res = verifier.AddPar2File(idx_path, false);
  const Result verify_res = (add_res == eSuccess) ? verifier.Verify() : add_res;
  if (verify_res != eSuccess)
  {
    std::cerr << "Par2Verifier failed for foo../data.bin: add_res=" << add_res
              << " verify_res=" << verify_res << std::endl;
    ok = false;
  }

  return ok;
}

} // namespace

int main()
{
  struct TestCase
  {
    const char *name;
    bool (*fn)();
  };
  const TestCase tests[] = {
    {"reference_helpers", TestReferenceHelpers},
    {"packet_header", TestPacketHeader},
    {"main_packet", TestMainPacket},
    {"file_description_packet", TestFileDescriptionPacket},
    {"ifsc_packet", TestIfscPacket},
    {"recovery_slice_packet", TestRecoverySlicePacket},
    {"creator_packet", TestCreatorPacket},
    {"optional_packets_and_edge_cases", TestOptionalPacketsAndEdgeCases},
    {"malformed_inputs", TestMalformedInputs},
    {"crc32_differential", TestCrc32Differential},
    {"recovery_exponent_out_of_range", TestRecoveryExponentOutOfRange},
    {"filename_dotdot_escaping", TestFilenameDotDotEscaping},
    {"description_packet_invalid_names", TestDescriptionPacketInvalidNames},
    {"unicode_filename_packet_nul_bytes", TestUnicodeFilenamePacketNulBytes},
    {"direct_load_alignment_checks", TestDirectLoadAlignmentChecks},
    {"duplicate_fileid_repair_crash", TestDuplicateFileIdRepairCrash},
    {"missing_desc_packet_corrupts_output", TestMissingDescPacketCorruptsOutput},
    {"filename_dotdot_false_positive", TestFilenameDotDotFalsePositive}
  };

  int failed = 0;
  for (const TestCase &tc : tests)
  {
    if (!tc.fn())
    {
      std::cerr << "FAILED: " << tc.name << std::endl;
      failed = 1;
    }
    else
    {
      std::cout << "PASSED: " << tc.name << std::endl;
    }
  }

  if (!failed)
  {
    std::cout << "SUCCESS: par2spec_test complete (CRCUpdateBlockAccelerated="
              << (CRCUpdateBlockAccelerated() ? "true" : "false") << ")." << std::endl;
  }

  return failed;
}
