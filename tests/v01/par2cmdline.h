//  This file is part of par2cmdline (a PAR 2.0 compatible file verification and
//  repair tool). See http://parchive.sourceforge.net for details of PAR 2.0.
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

//  Minimal shim header for compiling par2cmdline 0.1 galois.{h,cpp} and
//  reedsolomon.{h,cpp} on modern LP64 compilers.
//
//  par2cmdline 0.1 defined u32 as unsigned long, which is 64-bit on LP64.
//  Here u32 is a 32-bit unsigned integer so 0.1 matches the format width.

#ifndef __V01_PAR2CMDLINE_H__
#define __V01_PAR2CMDLINE_H__

// par2cmdline 0.1 assumes GaussElim never hits a zero pivot and calls
// assert(pivotvalue != 0) immediately before its `if (pivotvalue == 0) return false`
// check. Disable asserts inside the isolated 0.1 translation units so
// PAR2_KEEP_ASSERTS and Debug builds can exercise that return-false path.
#ifndef NDEBUG
#define NDEBUG
#endif

// par2cmdline 0.1 maps `new` to `DEBUG_NEW` under MSVC debug builds.
#if defined(_MSC_VER) && defined(_DEBUG) && !defined(DEBUG_NEW)
#define DEBUG_NEW new
#endif

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstring>
#include <iostream>
#include <vector>

using namespace std;

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;

#define LONGMULTIPLY

typedef enum Result
{
  eSuccess = 0
} Result;

#include "galois.h"
#include "reedsolomon.h"

#endif // __V01_PAR2CMDLINE_H__
