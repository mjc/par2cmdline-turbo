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

// Include standard library headers before redefining protected so no STL
// header is parsed with altered access specifiers.
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <vector>

// Expose ReedSolomon::leftmatrix and datapresent so the cross-check can read
// the computed factors and invoke Process with a single arbitrary factor.
#define protected public
#include "par2cmdline.h"
#undef protected

#include "v01_bridge.h"

namespace par2_v01
{

namespace
{

struct FactorMultiplier : ::ReedSolomon
{
  FactorMultiplier()
  {
    leftmatrix = new ::Galois[1];
    datapresent = 1;
  }
};

struct StreamSilence
{
  std::ostringstream sink;
  std::streambuf *old_cout;
  std::streambuf *old_cerr;

  StreamSilence()
    : old_cout(std::cout.rdbuf(sink.rdbuf())),
      old_cerr(std::cerr.rdbuf(sink.rdbuf()))
  {}

  ~StreamSilence()
  {
    std::cout.rdbuf(old_cout);
    std::cerr.rdbuf(old_cerr);
  }

  StreamSilence(const StreamSilence &) = delete;
  StreamSilence &operator=(const StreamSilence &) = delete;
};

} // namespace

void multiply_add(uint16_t factor, size_t size, const void *input, void *output)
{
  static FactorMultiplier mul;
  mul.leftmatrix[0] = ::Galois(factor);
  mul.Process(size, 0, input, 0, output);
}

bool compute_matrix(const std::vector<bool> &in_present,
                    const std::vector<uint16_t> &exponents,
                    bool repair,
                    std::vector<uint16_t> &matrix,
                    unsigned int rows)
{
  // par2cmdline 0.1 prints progress/errors directly to cout and cerr.
  StreamSilence silence;

  ::ReedSolomon rs;
  bool ok = rs.SetInput(in_present);
  for (uint16_t exp : exponents)
    ok = ok && rs.SetOutput(repair, exp);
  ok = ok && rs.Compute();

  if (!ok)
    return false;

  matrix.clear();
  const size_t total = (size_t)rows * in_present.size();
  matrix.reserve(total);
  for (size_t i = 0; i < total; ++i)
    matrix.push_back(rs.leftmatrix[i].Value());
  return true;
}

} // namespace par2_v01
