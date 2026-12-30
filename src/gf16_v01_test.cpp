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

//  Cross-checks current GF16 multiply and Reed-Solomon matrices against the
//  original par2cmdline 0.1 implementation (git 856eed8, with the 4012a54
//  table-bounds fix and a 32-bit u32 shim). Little-endian only; skipped on
//  big-endian hosts.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include "libpar2internal.h"
#include "reedsolomon.h"
#include "v01/v01_bridge.h"

using namespace par2;

namespace
{

#if defined(WORDS_BIGENDIAN) || (defined(__BYTE_ORDER__) && defined(__ORDER_BIG_ENDIAN__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
const bool kBigEndian = true;
#else
const bool kBigEndian = false;
#endif

std::string hex16(uint16_t v)
{
  std::ostringstream out;
  out << "0x" << std::hex << std::setw(4) << std::setfill('0') << v;
  return out.str();
}

bool test_multiplies()
{
  // Cover every low-byte and high-byte value independently plus edge/random
  // values. Keep lengths a multiple of 4 bytes as par2cmdline 0.1 requires.
  std::set<uint16_t> sample_set;
  for (unsigned int b = 0; b < 256; ++b)
  {
    sample_set.insert((uint16_t)b);
    sample_set.insert((uint16_t)(b << 8));
    sample_set.insert((uint16_t)((b << 8) | b));
  }
  sample_set.insert(0x100b);
  sample_set.insert(0x1234);
  sample_set.insert(0x5555);
  sample_set.insert(0xaaaa);
  sample_set.insert(0xbeef);
  sample_set.insert(0xffff);

  std::mt19937 rng(0x30303131u);
  while (sample_set.size() < 1024)
    sample_set.insert((uint16_t)(rng() & 0xffff));

  std::vector<uint16_t> factors(sample_set.begin(), sample_set.end());
  std::vector<uint16_t> words(sample_set.begin(), sample_set.end());

  const size_t nbytes = words.size() * sizeof(uint16_t);
  std::vector<uint16_t> got(words.size());
  std::vector<uint16_t> want(words.size());

  ReedSolomon<Galois16> rs;
  for (uint16_t f : factors)
  {
    std::fill(got.begin(), got.end(), (uint16_t)0x5aa5);
    std::fill(want.begin(), want.end(), (uint16_t)0x5aa5);

    rs.MultiplyAdd(f, nbytes, words.data(), got.data());
    par2_v01::multiply_add(f, nbytes, words.data(), want.data());

    for (size_t i = 0; i < words.size(); ++i)
    {
      if (got[i] != want[i])
      {
        std::cerr << "v0.1 multiply mismatch: factor " << hex16(f)
                  << " * word " << hex16(words[i])
                  << " gave " << hex16((uint16_t)(got[i] ^ 0x5aa5))
                  << ", v0.1 gave " << hex16((uint16_t)(want[i] ^ 0x5aa5))
                  << std::endl;
        return false;
      }
    }
  }
  return true;
}

bool test_matrices()
{
  std::mt19937 rng(0x76303132u);
  int compared = 0;
  int v01_refused = 0;
  int current_refused = 0;

  for (int trial = 0; trial < 200; ++trial)
  {
    const unsigned int in_count = 1 + (rng() % 120);
    const bool repair = (trial & 1) != 0;
    const unsigned int max_rows = std::min<unsigned int>(in_count, 40);
    const unsigned int rows = 1 + (rng() % max_rows);

    std::vector<bool> in_present(in_count, true);
    if (repair)
    {
      unsigned int placed = 0;
      while (placed < rows)
      {
        unsigned int idx = rng() % in_count;
        if (in_present[idx])
        {
          in_present[idx] = false;
          ++placed;
        }
      }
    }

    std::set<uint16_t> exp_set;
    while (exp_set.size() < rows)
      exp_set.insert((uint16_t)(rng() % 65535));
    std::vector<uint16_t> exponents(exp_set.begin(), exp_set.end());

    std::vector<uint16_t> v01_mat;
    bool v01_ok = par2_v01::compute_matrix(in_present, exponents, repair, v01_mat, rows);

    ReedSolomon<Galois16> rs;
    bool cur_ok = repair ? rs.SetInput(in_present) : rs.SetInput(in_count);
    for (uint16_t exp : exponents)
      cur_ok = cur_ok && rs.SetOutput(repair, exp);
    cur_ok = cur_ok && rs.Compute(nullptr);

    if (!v01_ok)
      ++v01_refused;
    if (!cur_ok)
      ++current_refused;

    // A matrix current solves while 0.1 refuses is expected on zero-pivot rows
    // because 0.1 had no row swap. Compare whenever both succeed.
    if (v01_ok && cur_ok)
    {
      ++compared;
      for (unsigned int r = 0; r < rows; ++r)
      {
        for (unsigned int c = 0; c < in_count; ++c)
        {
          uint16_t got = rs.GetFactor(c, r);
          uint16_t want = v01_mat[(size_t)r * in_count + c];
          if (got != want)
          {
            std::cerr << "v0.1 matrix mismatch at trial " << trial
                      << " (" << (repair ? "repair" : "create")
                      << ", row " << r << ", col " << c << "): got "
                      << hex16(got) << ", v0.1 gave " << hex16(want)
                      << std::endl;
            return false;
          }
        }
      }
    }
    else if (v01_ok && !cur_ok)
    {
      std::cerr << "v0.1 accepted trial " << trial
                << " but current refused it" << std::endl;
      return false;
    }
  }

  // Known difference: 0.1 had no row swap on a zero pivot.
  std::vector<uint16_t> zero_pivot_mat;
  bool v01_zero_pivot = par2_v01::compute_matrix(
    {false, true, false, true, false}, {0, 21845, 21846}, true, zero_pivot_mat, 3);
  if (v01_zero_pivot)
  {
    std::cerr << "unexpected: v0.1 solved the zero-pivot case without row swapping"
              << std::endl;
    return false;
  }

  if (compared == 0)
  {
    std::cerr << "v0.1 matrix test compared 0 matrices" << std::endl;
    return false;
  }

  std::cout << "gf16_v01_test: compared " << compared
            << " matrices (v0.1 refused " << v01_refused
            << ", current refused " << current_refused << ")" << std::endl;
  return true;
}

} // namespace

int main()
{
  if (kBigEndian)
  {
    std::cout << "SKIP: gf16_v01_test is little-endian only" << std::endl;
    return 77;
  }

  if (!test_multiplies())
  {
    std::cerr << "FAILED: test_multiplies" << std::endl;
    return 1;
  }
  if (!test_matrices())
  {
    std::cerr << "FAILED: test_matrices" << std::endl;
    return 1;
  }

  std::cout << "SUCCESS: gf16_v01_test complete." << std::endl;
  return 0;
}
