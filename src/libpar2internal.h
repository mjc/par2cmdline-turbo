//  This file is part of par2cmdline (a PAR 2.0 compatible file verification and
//  repair tool). See http://parchive.sourceforge.net for details of PAR 2.0.
//
//  Copyright (c) 2003 Peter Brian Clements
//  Copyright (c) 2019 Michael D. Nahas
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

#ifndef __PARCMDLINE_H__
#define __PARCMDLINE_H__

#ifdef _WIN32
// Windows includes
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>

// System includes
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <ctype.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <io.h>
#include <fcntl.h>
#include <assert.h>

#define snprintf _snprintf_s
#define unlink   _unlink

#define __LITTLE_ENDIAN 1234
#define __BIG_ENDIAN    4321
#define __PDP_ENDIAN    3412

#define __BYTE_ORDER __LITTLE_ENDIAN

#ifndef _SIZE_T_DEFINED
#  ifdef _WIN64
typedef unsigned __int64 size_t;
#  else
typedef unsigned int     size_t;
#  endif
#  define _SIZE_T_DEFINED
#endif

#ifdef HAVE_CONFIG_H
#include <config.h>
#endif

#else // _WIN32
#ifdef HAVE_CONFIG_H

#include <config.h>

#ifdef HAVE_STDLIB_H
#  include <stdlib.h>
#endif

#ifdef HAVE_STDIO_H
#  include <stdio.h>
#endif

#include <fcntl.h>

#if HAVE_DIRENT_H
#  include <dirent.h>
#  define NAMELEN(dirent) strlen((dirent)->d_name)
#else
#  define dirent direct
#  define NAMELEN(dirent) (dirent)->d_namelen
#  if HAVE_SYS_NDIR_H
#    include <sys/ndir.h>
#  endif
#  if HAVE_SYS_DIR_H
#    include <sys/dir.h>
#  endif
#  if HAVE_NDIR_H
#    include <ndir.h>
#  endif
#endif

#if STDC_HEADERS
#  include <string.h>
#else
#  if !HAVE_MEMCPY
#    define memcpy(d, s, n) bcopy((s), (d), (n))
#  endif
#endif

#if HAVE_MEMORY_H
#  include <memory.h>
#endif



#if HAVE_SYS_STAT_H
#  include <sys/stat.h>
#endif

#if HAVE_LIMITS_H
#  include <limits.h>
#endif

#if HAVE_SYS_TYPES_H
#  include <sys/types.h>
#endif

#if HAVE_UNISTD_H
#  include <unistd.h>
#endif

#include <errno.h>

#ifdef _WIN32
// _WIN32: Redefine _MAX_PATH to support Windows long paths (\\?\ prefix)
// Windows normally defines _MAX_PATH as 260, but with long path support
// enabled and the \\?\ prefix, paths can be up to 32767 characters
#   define _MAX_PATH 32767
#else
#   define _MAX_PATH 4095
#endif


#if HAVE_ENDIAN_H
#  include <endian.h>
#  ifndef __LITTLE_ENDIAN
#    ifdef _LITTLE_ENDIAN
#      define __LITTLE_ENDIAN _LITTLE_ENDIAN
#      define __BIG_ENDIAN _BIG_ENDIAN
#      define __PDP_ENDIAN _PDP_ENDIAN
#      define __BYTE_ORDER _BYTE_ORDER
#    else
#      error <endian.h> does not define __LITTLE_ENDIAN etc.
#    endif
#  endif
#else
#  define __LITTLE_ENDIAN 1234
#  define __BIG_ENDIAN    4321
#  define __PDP_ENDIAN    3412
#  if WORDS_BIGENDIAN
#    define __BYTE_ORDER __BIG_ENDIAN
#  else
#    define __BYTE_ORDER __LITTLE_ENDIAN
#  endif
#endif

#else // HAVE_CONFIG_H

#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
#include <string.h>
#include <stdlib.h>
#include <ctype.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <dirent.h>
#include <assert.h>

#include <errno.h>

#define _MAX_PATH 4095

#endif
#endif

#define NUM_TRANSFER_BUFFERS 8 // must be >= 2
#define NUM_PARPAR_BUFFERS 12 // maximum number of internal ParPar staging buffers
#define MAX_CHUNK_SIZE 128*1048576 // too large chunks are likely detrimental to performance; set to 0 to disable

#define LONGMULTIPLY

// STL includes
#include <list>
#include <map>
#include <vector>
#include <string>
#include <sstream>
#include <algorithm>
#include <memory>

#include <ctype.h>
#include <iomanip>
#include <codecvt>

#include <cassert>

#ifdef offsetof
#undef offsetof
#endif
#define offsetof(TYPE, MEMBER) ((size_t) ((char*)(&((TYPE *)1)->MEMBER) - (char*)1))

// par2cmdline includes
#include "libpar2.h"

#include "letype.h"
#include "progressmeter.h"

#include "galois.h"
#include "crc.h"
#include "md5.h"
#include "par2fileformat.h"

#include "diskfile.h"
#include "datablock.h"

#include "criticalpacket.h"
#include "par2creatorsourcefile.h"

#include "mainpacket.h"
#include "creatorpacket.h"
#include "descriptionpacket.h"
#include "verificationpacket.h"
#include "recoverypacket.h"

#include "par2repairersourcefile.h"

#include "filechecksummer.h"
#include "verificationhashtable.h"

#include "par2creator.h"
#include "par2repairer.h"

#include "par1fileformat.h"
#include "par1repairersourcefile.h"
#include "par1repairer.h"

#include <condition_variable>
#include <mutex>
#include <thread>

// Overlaps sequential DataBlock reads across the NUM_TRANSFER_BUFFERS ring with
// downstream computation.
template <typename BlockAccessor>
struct SequentialBlockPrefetch {
  std::mutex mtx;
  std::condition_variable cv;
  u32 loaded = 0;
  u32 retired = 0;
  u32 ring_cap = 0;
  bool read_ok = true;
  bool stop = false;
  std::vector<size_t> read_lens;
  std::thread reader;

  ~SequentialBlockPrefetch() {
    {
      std::lock_guard<std::mutex> lk(mtx);
      stop = true;
    }
    cv.notify_all();
    if (reader.joinable())
      reader.join();
  }

  void start(u32 blockcount, u32 ring_size, u64 blockoffset, size_t blocklength,
             void *transferbuffer, size_t chunksize, BlockAccessor get_block)
  {
    ring_cap = ring_size;
    read_lens.assign(ring_size, 0);
    reader = std::thread([this, blockcount, ring_size, blockoffset, blocklength,
                          transferbuffer, chunksize, get_block]() {
      DiskFile *reader_lastopenfile = NULL;
      for (u32 rb = 0; rb < blockcount; ++rb) {
        {
          std::unique_lock<std::mutex> lk(mtx);
          cv.wait(lk, [&]() { return stop || (rb - retired < ring_size); });
          if (stop)
            break;
        }

        DataBlock *sb = get_block(rb);
        const u32 slot = rb % ring_size;
        if (sb->GetLength() <= blockoffset) {
          read_lens[slot] = 0;
        } else {
          if (reader_lastopenfile != sb->GetDiskFile()) {
            if (reader_lastopenfile != NULL)
              reader_lastopenfile->Close();
            reader_lastopenfile = sb->GetDiskFile();
            if (!reader_lastopenfile->Open()) {
              reader_lastopenfile = NULL;
              {
                std::lock_guard<std::mutex> lk(mtx);
                read_ok = false;
              }
              cv.notify_all();
              return;
            }
          }

          void *dst = (char*)transferbuffer + chunksize * slot;
          size_t rlen = 0;
          if (!sb->ReadDataNoPad(blockoffset, blocklength, dst, rlen)) {
            if (reader_lastopenfile != NULL) {
              reader_lastopenfile->Close();
              reader_lastopenfile = NULL;
            }
            {
              std::lock_guard<std::mutex> lk(mtx);
              read_ok = false;
            }
            cv.notify_all();
            return;
          }
          read_lens[slot] = rlen;
        }

        {
          std::lock_guard<std::mutex> lk(mtx);
          loaded = rb + 1;
        }
        cv.notify_all();
      }
      if (reader_lastopenfile != NULL)
        reader_lastopenfile->Close();
    });
  }

  bool wait_ready(u32 idx) {
    std::unique_lock<std::mutex> lk(mtx);
    cv.wait(lk, [&]() { return !read_ok || loaded > idx; });
    return loaded > idx;
  }

  size_t slot_len(u32 idx) const {
    return read_lens[idx % ring_cap];
  }

  void mark_retired(u32 count) {
    {
      std::lock_guard<std::mutex> lk(mtx);
      retired = count;
    }
    cv.notify_one();
  }
};

#ifdef _WIN32
#include "utf8.h"
#endif

// Heap checking
#ifdef _MSC_VER
#define _CRTDBG_MAP_ALLOC
#include <crtdbg.h>
#define DEBUG_NEW new(_NORMAL_BLOCK, THIS_FILE, __LINE__)
#endif

#endif // __PARCMDLINE_H__
