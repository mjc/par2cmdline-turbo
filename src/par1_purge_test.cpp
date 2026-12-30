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

#include <cstddef>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef _WIN32
#include <direct.h>
#include <process.h>
#else
#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

#include <par2/cli.h>

#include "libpar2internal.h"

using namespace par2;

static void RemoveTree(const std::string &path)
{
#ifdef _WIN32
  std::unique_ptr<std::list<std::string> > files = DiskFile::FindFiles(path, "*", false);
  if (files)
  {
    for (const std::string &f : *files)
    {
      DiskFile df;
      if (df.Open(f))
      {
        df.Close();
        df.Delete();
      }
    }
  }
  _rmdir(path.c_str());
#else
  DIR *dir = opendir(path.c_str());
  if (!dir)
    return;

  struct dirent *entry = 0;
  while ((entry = readdir(dir)) != 0)
  {
    if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
      continue;

    const std::string child = path + PATHSEP + entry->d_name;
    struct stat st;
    if (lstat(child.c_str(), &st) == 0 && S_ISDIR(st.st_mode))
      RemoveTree(child);
    else
      unlink(child.c_str());
  }

  closedir(dir);
  rmdir(path.c_str());
#endif
}

class TempDir
{
public:
  explicit TempDir(const char *tag) : path()
  {
#ifdef _WIN32
    const std::string dir = std::string("par1_purge_") + tag + "_" + std::to_string(_getpid());
    if (_mkdir(dir.c_str()) == 0)
      path = dir;
#else
    std::string tmpl = std::string("/tmp/par1_purge_") + tag + "_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    if (mkdtemp(buf.data()) != 0)
      path = buf.data();
#endif
  }

  ~TempDir(void)
  {
    if (!path.empty())
      RemoveTree(path);
  }

  TempDir(const TempDir &) = delete;
  TempDir &operator=(const TempDir &) = delete;

  bool Valid(void) const { return !path.empty(); }
  const std::string &Path(void) const { return path; }
  std::string Join(const std::string &name) const { return path + PATHSEP + name; }

private:
  std::string path;
};

static bool WriteBytes(const std::string &filename, const void *data, size_t size)
{
  DiskFile df;
  if (!df.Create(filename, size))
    return false;
  if (size > 0 && !df.Write(0, data, size))
  {
    df.Close();
    return false;
  }
  return df.Close();
}

static bool WriteBytes(const std::string &filename, const std::vector<u8> &data)
{
  return WriteBytes(filename, data.empty() ? 0 : data.data(), data.size());
}

static bool WriteText(const std::string &filename, const std::string &text)
{
  return WriteBytes(filename, text.data(), text.size());
}

static MD5Hash ComputeMD5(const std::vector<u8> &data)
{
  MD5Context ctx;
  if (!data.empty())
    ctx.Update(data.data(), data.size());
  MD5Hash hash;
  ctx.Final(hash);
  return hash;
}

static std::vector<u8> BuildPar1Index(const std::string &source_name, const std::vector<u8> &data)
{
  const MD5Hash hash = ComputeMD5(data);
  const u64 entrysize = sizeof(PAR1FILEENTRY) + source_name.size() * sizeof(u16);
  std::vector<u8> filelist(static_cast<size_t>(entrysize), 0);

  PAR1FILEENTRY entry;
  memset(&entry, 0, sizeof(entry));
  entry.entrysize = entrysize;
  entry.status = INPARITYVOLUME;
  entry.filesize = data.size();
  entry.hashfull = hash;
  entry.hash16k = hash;
  memcpy(filelist.data(), &entry, sizeof(entry));

  for (size_t i = 0; i < source_name.size(); ++i)
  {
    leu16 cu;
    cu = static_cast<u16>(static_cast<unsigned char>(source_name[i]));
    memcpy(filelist.data() + sizeof(PAR1FILEENTRY) + i * sizeof(u16), &cu, sizeof(cu));
  }

  std::vector<u8> buf(sizeof(PAR1FILEHEADER) + filelist.size(), 0);
  PAR1FILEHEADER header;
  memset(&header, 0, sizeof(header));
  header.magic = par1_magic;
  header.fileversion = 0x00010000;
  header.programversion = 0x01000000;
  header.sethash = ComputeMD5(filelist);
  header.volumenumber = 0;
  header.numberoffiles = 1;
  header.filelistoffset = sizeof(PAR1FILEHEADER);
  header.filelistsize = filelist.size();

  memcpy(buf.data(), &header, sizeof(header));
  memcpy(buf.data() + sizeof(PAR1FILEHEADER), filelist.data(), filelist.size());

  MD5Context ctx;
  ctx.Update(buf.data() + offsetof(PAR1FILEHEADER, sethash),
             buf.size() - offsetof(PAR1FILEHEADER, sethash));
  MD5Hash control;
  ctx.Final(control);
  memcpy(buf.data() + offsetof(PAR1FILEHEADER, controlhash), &control, sizeof(control));
  return buf;
}

struct Par1Access : Par1Repairer
{
  using Par1Repairer::IsParFilename;
};

// Pair 1: IsParFilename prefix match and parlist populated before validation.
static bool test_par1_is_par_filename_and_purge(void)
{
  bool ok = true;

  const char *reject[] = {
    "important.part1",
    "file.par2",
    "file.p012",
    "file.par.bak",
    "noext",
    "a.pa",
    "a.p1",
  };
  for (const char *name : reject)
  {
    if (Par1Access::IsParFilename(name))
    {
      std::cout << "  IsParFilename(\"" << name << "\") returned true (expected false)" << std::endl;
      ok = false;
    }
  }

  const char *accept[] = {
    "set.par",
    "set.PAR",
    "set.p01",
    "set.P99",
  };
  for (const char *name : accept)
  {
    if (!Par1Access::IsParFilename(name))
    {
      std::cout << "  IsParFilename(\"" << name << "\") returned false (expected true)" << std::endl;
      ok = false;
    }
  }

  TempDir dir("ispar");
  if (!dir.Valid())
  {
    std::cout << "  failed to create temp dir" << std::endl;
    return false;
  }

  const std::vector<u8> data(32, 0x42);
  const std::string par_path = dir.Join("set.par");
  const std::string important_path = dir.Join("important.part1");
  const std::string corrupt_p01_path = dir.Join("set.p01");

  if (!WriteBytes(dir.Join("data.bin"), data) ||
      !WriteBytes(par_path, BuildPar1Index("data.bin", data)) ||
      !WriteText(important_path, "keep me") ||
      !WriteText(corrupt_p01_path, "not a valid par1 volume"))
  {
    std::cout << "  failed to write test files" << std::endl;
    return false;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  const char *argv[] = {"par2", "r", "-p", par_path.c_str(), important_path.c_str()};
  const Result rc = run(5, argv, sout, serr);
  if (rc != eSuccess)
  {
    std::cout << "  repair returned " << static_cast<int>(rc) << " (expected eSuccess)" << std::endl;
    ok = false;
  }
  if (DiskFile::FileExists(par_path))
  {
    std::cout << "  valid set.par was not purged" << std::endl;
    ok = false;
  }
  if (!DiskFile::FileExists(important_path))
  {
    std::cout << "  important.part1 was deleted by purge" << std::endl;
    ok = false;
  }
  if (!DiskFile::FileExists(corrupt_p01_path))
  {
    std::cout << "  corrupt set.p01 was deleted by purge" << std::endl;
    ok = false;
  }

  return ok;
}

// Pair 2: verify -p on a corrupt PAR1 file returns eInsufficientCriticalData
// without printing "All files are correct" or deleting the file.
static bool test_par1_corrupt_verify_purge(void)
{
  TempDir dir("corrupt");
  if (!dir.Valid())
  {
    std::cout << "  failed to create temp dir" << std::endl;
    return false;
  }

  const std::string par_path = dir.Join("corrupt.par");
  if (!WriteText(par_path, "NOT A VALID PAR1"))
  {
    std::cout << "  failed to write corrupt.par" << std::endl;
    return false;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  const char *argv[] = {"par2", "verify", "-p", par_path.c_str()};
  const Result rc = run(4, argv, sout, serr);
  const bool exists = DiskFile::FileExists(par_path);
  const bool claimed_ok = sout.str().find("All files are correct") != std::string::npos;

  bool ok = true;
  if (rc != eInsufficientCriticalData)
  {
    std::cout << "  verify returned " << static_cast<int>(rc)
              << " (expected " << static_cast<int>(eInsufficientCriticalData) << ")" << std::endl;
    ok = false;
  }
  if (!exists)
  {
    std::cout << "  corrupt.par was deleted by verify -p" << std::endl;
    ok = false;
  }
  if (claimed_ok)
  {
    std::cout << "  verify printed \"All files are correct\" for corrupt.par" << std::endl;
    ok = false;
  }
  return ok;
}

// Pair 3: verify -p only purges PAR2 files that contributed packets
// (packetsfound > 0), preserving unrelated foreign-setid files.
static bool test_par2_purge_preserves_foreign_set(void)
{
  TempDir dir("foreign");
  if (!dir.Valid())
  {
    std::cout << "  failed to create temp dir" << std::endl;
    return false;
  }

  auto make_set = [&](const std::string &data_name, u8 fill, const std::string &par_name) -> bool
  {
    const std::string data_path = dir.Join(data_name);
    const std::vector<u8> data(2048, fill);
    if (!WriteBytes(data_path, data))
      return false;

    Par2Creator creator(dir.Path());
    std::vector<std::string> sources = {data_path};
    creator.SetSourceFiles(sources);
    creator.SetBlockSize(512);
    creator.SetRecoveryBlockCount(1);
    creator.SetRecoveryFileScheme(scUniform, 1);
    return creator.Create(dir.Join(par_name)) == eSuccess;
  };

  const std::string archive = dir.Join("archive.par2");
  const std::string archive_other = dir.Join("archive.other.par2");
  if (!make_set("f1.bin", 0x11, "archive.par2") ||
      !make_set("f2.bin", 0x22, "archive.other.par2"))
  {
    std::cout << "  failed to create PAR2 test sets" << std::endl;
    return false;
  }

  std::ostringstream sout;
  std::ostringstream serr;
  const char *argv[] = {"par2", "verify", "-p", archive.c_str()};
  const Result rc = run(4, argv, sout, serr);

  bool ok = true;
  if (rc != eSuccess)
  {
    std::cout << "  verify returned " << static_cast<int>(rc) << " (expected eSuccess)" << std::endl;
    ok = false;
  }
  if (DiskFile::FileExists(archive))
  {
    std::cout << "  archive.par2 was not purged" << std::endl;
    ok = false;
  }
  if (!DiskFile::FileExists(archive_other))
  {
    std::cout << "  foreign archive.other.par2 was purged" << std::endl;
    ok = false;
  }
  return ok;
}

int main(void)
{
  bool all_ok = true;

  if (!test_par1_is_par_filename_and_purge())
  {
    std::cout << "FAIL test_par1_is_par_filename_and_purge" << std::endl;
    all_ok = false;
  }
  else
  {
    std::cout << "PASS test_par1_is_par_filename_and_purge" << std::endl;
  }

  if (!test_par1_corrupt_verify_purge())
  {
    std::cout << "FAIL test_par1_corrupt_verify_purge" << std::endl;
    all_ok = false;
  }
  else
  {
    std::cout << "PASS test_par1_corrupt_verify_purge" << std::endl;
  }

  if (!test_par2_purge_preserves_foreign_set())
  {
    std::cout << "FAIL test_par2_purge_preserves_foreign_set" << std::endl;
    all_ok = false;
  }
  else
  {
    std::cout << "PASS test_par2_purge_preserves_foreign_set" << std::endl;
  }

  return all_ok ? 0 : 1;
}
