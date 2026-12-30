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

//  Opt-in test checking the original par2cmdline 0.1 GF16 code directly
//  against tests/gf16_reference_data.h (little-endian only; skipped on
//  big-endian hosts). Not built or run by default on CI.

#ifdef HAVE_CONFIG_H
#include "config.h"
#endif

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

#include "gf16_reference_data.h"
#include "v01/v01_bridge.h"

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

uint16_t ref_mul_direct(uint16_t a, uint16_t b)
{
  uint16_t result = 0;
  for (unsigned int i = 0; i < 16; ++i)
  {
    if (((a >> i) & 1) == 0)
      continue;
    for (unsigned int j = 0; j < 16; ++j)
    {
      if (((b >> j) & 1) != 0)
        result ^= par2_gf16_ref::kPow2[i + j];
    }
  }
  return result;
}

uint16_t ref_pow(uint16_t base, unsigned int exp)
{
  uint16_t result = 1;
  uint16_t cur = base;
  while (exp > 0)
  {
    if ((exp & 1) != 0)
      result = ref_mul_direct(result, cur);
    exp >>= 1;
    if (exp > 0)
      cur = ref_mul_direct(cur, cur);
  }
  return result;
}

bool test_multiplies()
{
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

  std::mt19937 rng(0x30303152u);
  while (sample_set.size() < 1024)
    sample_set.insert((uint16_t)(rng() & 0xffff));

  std::vector<uint16_t> factors(sample_set.begin(), sample_set.end());
  std::vector<uint16_t> words(sample_set.begin(), sample_set.end());

  const size_t nbytes = words.size() * sizeof(uint16_t);
  const uint16_t init = 0x5aa5;
  std::vector<uint16_t> out(words.size());

  for (uint16_t f : factors)
  {
    std::fill(out.begin(), out.end(), init);
    par2_v01::multiply_add(f, nbytes, words.data(), out.data());

    for (size_t i = 0; i < words.size(); ++i)
    {
      uint16_t got = (uint16_t)(out[i] ^ init);
      uint16_t want = ref_mul_direct(f, words[i]);
      if (got != want)
      {
        std::cerr << "v0.1 vs ref multiply mismatch: factor " << hex16(f)
                  << " * word " << hex16(words[i])
                  << " gave " << hex16(got)
                  << ", ref gave " << hex16(want) << std::endl;
        return false;
      }
    }
  }
  return true;
}

bool test_matrices()
{
  std::mt19937 rng(0x76303152u);
  int create_checked = 0;
  int repair_checked = 0;
  int v01_refused = 0;

  for (int trial = 0; trial < 200; ++trial)
  {
    const unsigned int in_count = 1 + (rng() % 120);
    const bool repair = (trial & 1) != 0;
    const unsigned int max_rows = std::min<unsigned int>(in_count, 40);
    const unsigned int rows = 1 + (rng() % max_rows);

    std::vector<bool> in_present(in_count, true);
    std::vector<unsigned int> missing_idx;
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
    std::vector<unsigned int> present_idx;
    for (unsigned int i = 0; i < in_count; ++i)
    {
      if (in_present[i])
        present_idx.push_back(i);
      else
        missing_idx.push_back(i);
    }

    std::set<uint16_t> exp_set;
    while (exp_set.size() < rows)
      exp_set.insert((uint16_t)(rng() % 65535));
    std::vector<uint16_t> exponents(exp_set.begin(), exp_set.end());

    std::vector<uint16_t> mat;
    if (!par2_v01::compute_matrix(in_present, exponents, repair, mat, rows))
    {
      ++v01_refused;
      continue;
    }

    if (!repair)
    {
      ++create_checked;
      for (unsigned int r = 0; r < rows; ++r)
      {
        for (unsigned int c = 0; c < in_count; ++c)
        {
          uint16_t got = mat[(size_t)r * in_count + c];
          uint16_t want = ref_pow(par2_gf16_ref::kInputConstants[c], exponents[r]);
          if (got != want)
          {
            std::cerr << "v0.1 create mismatch at trial " << trial
                      << " (row " << r << ", col " << c << "): got "
                      << hex16(got) << ", ref gave " << hex16(want) << std::endl;
            return false;
          }
        }
      }
    }
    else
    {
      ++repair_checked;
      // Build E_used: surviving input unit vectors first, then recovery rows.
      std::vector<uint16_t> e_used((size_t)in_count * in_count, 0);
      for (size_t p = 0; p < present_idx.size(); ++p)
        e_used[p * in_count + present_idx[p]] = 1;
      for (size_t k = 0; k < exponents.size(); ++k)
      {
        size_t row_off = (present_idx.size() + k) * in_count;
        for (unsigned int c = 0; c < in_count; ++c)
          e_used[row_off + c] = ref_pow(par2_gf16_ref::kInputConstants[c], exponents[k]);
      }

      // Verify R * E_used == identity rows selecting missing_idx.
      for (unsigned int r = 0; r < rows; ++r)
      {
        for (unsigned int c = 0; c < in_count; ++c)
        {
          uint16_t acc = 0;
          for (unsigned int k = 0; k < in_count; ++k)
            acc ^= ref_mul_direct(mat[(size_t)r * in_count + k], e_used[(size_t)k * in_count + c]);
          uint16_t want = (c == missing_idx[r]) ? 1 : 0;
          if (acc != want)
          {
            std::cerr << "v0.1 repair mismatch at trial " << trial
                      << " (row " << r << ", col " << c << "): got "
                      << hex16(acc) << ", expected " << hex16(want) << std::endl;
            return false;
          }
        }
      }
    }
  }

  // Known limitation: 0.1 has no row swap on a zero pivot.
  std::vector<uint16_t> zero_pivot_mat;
  if (par2_v01::compute_matrix(
        {false, true, false, true, false}, {0, 21845, 21846}, true, zero_pivot_mat, 3))
  {
    std::cerr << "unexpected: v0.1 solved the zero-pivot case without row swapping"
              << std::endl;
    return false;
  }

  if (create_checked == 0 || repair_checked == 0)
  {
    std::cerr << "v0.1 reference matrix test skipped too many matrices (create="
              << create_checked << ", repair=" << repair_checked << ")" << std::endl;
    return false;
  }

  std::cout << "gf16_v01_reference_test: checked " << create_checked
            << " create and " << repair_checked
            << " repair matrices (v0.1 refused " << v01_refused << ")" << std::endl;
  return true;
}

} // namespace

int main()
{
  if (kBigEndian)
  {
    std::cout << "SKIP: gf16_v01_reference_test is little-endian only" << std::endl;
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

  std::cout << "SUCCESS: gf16_v01_reference_test complete." << std::endl;
  return 0;
}
