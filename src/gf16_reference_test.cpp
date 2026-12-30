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

//  Tests GF(2^16) multiplication, input constants, create/repair matrices, and
//  buffer handling against the PAR 2.0 GF(2^16) reference data in
//  tests/gf16_reference_data.h. This file does not use Galois16 or its tables
//  for expected values.

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include "libpar2internal.h"
#include "reedsolomon.h"
#include "gf16_reference_data.h"

using namespace par2;

namespace
{

std::string hex16(uint16_t v)
{
  std::ostringstream out;
  out << "0x" << std::hex << std::setw(4) << std::setfill('0') << v;
  return out.str();
}

uint16_t read_le16(const u8 *p)
{
  return (uint16_t)(p[0] | ((uint16_t)p[1] << 8));
}

void write_le16(u8 *p, uint16_t v)
{
  p[0] = (u8)(v & 0xff);
  p[1] = (u8)((v >> 8) & 0xff);
}

// Direct reference multiply from the 31 proven powers x^0..x^30.
// Easy to verify by eye: XOR kPow2[i + j] over set bits i of a and j of b.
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

// Expand the 31 proven powers into byte tables for one fixed factor.
// Because GF(2^16) multiplication is linear over XOR:
//   factor * word = lo[low byte] ^ hi[high byte].
struct RefMulTable
{
  uint16_t lo[256];
  uint16_t hi[256];

  explicit RefMulTable(uint16_t factor)
  {
    uint16_t shifted[16] = {};
    for (unsigned int i = 0; i < 16; ++i)
    {
      if (((factor >> i) & 1) != 0)
      {
        for (unsigned int j = 0; j < 16; ++j)
          shifted[j] ^= par2_gf16_ref::kPow2[i + j];
      }
    }
    for (unsigned int b = 0; b < 256; ++b)
    {
      uint16_t lv = 0;
      uint16_t hv = 0;
      for (unsigned int bit = 0; bit < 8; ++bit)
      {
        if (((b >> bit) & 1) != 0)
        {
          lv ^= shifted[bit];
          hv ^= shifted[bit + 8];
        }
      }
      lo[b] = lv;
      hi[b] = hv;
    }
  }

  uint16_t mul(uint16_t word) const
  {
    return (uint16_t)(lo[word & 0xff] ^ hi[word >> 8]);
  }
};

uint16_t ref_pow(uint16_t base, unsigned int exp)
{
  uint16_t result = 1;
  uint16_t cur = base;
  while (exp > 0)
  {
    if (exp & 1)
      result = ref_mul_direct(result, cur);
    exp >>= 1;
    if (exp > 0)
      cur = ref_mul_direct(cur, cur);
  }
  return result;
}

// Non-zero initial output pattern so a multiply that overwrites instead of
// XOR-accumulating fails immediately.
uint16_t init_pattern(size_t index)
{
  uint16_t val = (uint16_t)((index * 0x9e37u) ^ 0x5aa5u);
  return val == 0 ? 1 : val;
}

bool should_run_full_sweep()
{
  const char *env = std::getenv("PAR2_GF16_SWEEP");
  if (env && env[0] != '\0')
  {
    std::string mode(env);
    if (mode == "full")
      return true;
    if (mode == "reduced")
      return false;
    std::cerr << "Unknown PAR2_GF16_SWEEP value '" << mode
              << "' (expected 'full' or 'reduced')" << std::endl;
    std::exit(2);
  }

  // Default to the reduced sweep under valgrind or sanitizers.
  if (std::getenv("PARVALGRINDOPTS") != nullptr)
    return false;
#if defined(__SANITIZE_ADDRESS__) || defined(__SANITIZE_THREAD__)
  return false;
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer)
  return false;
#endif
#endif
  return true;
}

unsigned int choose_thread_count()
{
  const char *env = std::getenv("PAR2_GF16_THREADS");
  if (env != nullptr)
  {
    bool all_digits = (env[0] != '\0');
    for (const char *p = env; *p != '\0'; ++p)
    {
      if (*p < '0' || *p > '9')
      {
        all_digits = false;
        break;
      }
    }
    errno = 0;
    char *end = nullptr;
    long n = all_digits ? std::strtol(env, &end, 10) : 0;
    if (!all_digits || errno != 0 || end == env || *end != '\0' || n < 1 || n > 64)
    {
      std::cerr << "Invalid PAR2_GF16_THREADS value '" << env
                << "' (expected integer 1..64)" << std::endl;
      std::exit(2);
    }
    return (unsigned int)n;
  }
  unsigned int hw = std::thread::hardware_concurrency();
  if (hw == 0)
    return 1;
  return std::min(hw, 8u);
}

// Confirm the byte-table expansion agrees with the direct bit-by-bit multiply.
bool test_ref_table()
{
  std::vector<uint16_t> samples = {
    0x0000, 0x0001, 0x0002, 0x0003, 0x00ff, 0x0100, 0x100b, 0x1234,
    0x5555, 0x8000, 0xaaaa, 0xbeef, 0xffff,
  };
  for (unsigned int bit = 0; bit < 16; ++bit)
    samples.push_back((uint16_t)(1u << bit));

  std::mt19937 rng(0x52454631u);
  for (int i = 0; i < 64; ++i)
    samples.push_back((uint16_t)(rng() & 0xffff));

  for (uint16_t f : samples)
  {
    RefMulTable ref(f);
    for (uint16_t w : samples)
    {
      uint16_t got = ref.mul(w);
      uint16_t want = ref_mul_direct(f, w);
      if (got != want)
      {
        std::cerr << "RefMulTable mismatch: factor " << hex16(f)
                  << " * word " << hex16(w) << " gave " << hex16(got)
                  << ", expected " << hex16(want) << std::endl;
        return false;
      }
    }
  }
  return true;
}

std::vector<uint16_t> make_reduced_values(uint32_t seed)
{
  std::set<uint16_t> values;
  // Cover every low-byte and high-byte value independently so the reduced
  // sweep exercises every entry of the four 256x256 long-multiply tables.
  for (unsigned int b = 0; b < 256; ++b)
  {
    values.insert((uint16_t)b);
    values.insert((uint16_t)(b << 8));
    values.insert((uint16_t)((b << 8) | b));
  }
  values.insert(0x100b);
  values.insert(0x1234);
  values.insert(0x5555);
  values.insert(0xaaaa);
  values.insert(0xbeef);
  values.insert(0xffff);

  std::mt19937 rng(seed);
  while (values.size() < 1024)
    values.insert((uint16_t)(rng() & 0xffff));

  return std::vector<uint16_t>(values.begin(), values.end());
}

bool test_multiply_sweep(bool full_sweep)
{
  const unsigned int nthreads = choose_thread_count();
  ReedSolomon<Galois16> rs;

  if (!full_sweep)
  {
    const std::vector<uint16_t> factors = make_reduced_values(0x11112222u);
    const std::vector<uint16_t> words = make_reduced_values(0x33334444u);
    const size_t nwords = words.size();
    const uint64_t total_pairs = (uint64_t)factors.size() * (uint64_t)nwords;

    std::cout << "gf16_reference_test: REDUCED multiply sweep ("
              << total_pairs << " pairs; set PAR2_GF16_SWEEP=full for all "
              << (uint64_t)65536 * 65536 << " pairs)" << std::endl;

    std::vector<u8> input(nwords * 2);
    std::vector<u8> output(nwords * 2);
    for (size_t i = 0; i < nwords; ++i)
      write_le16(input.data() + i * 2, words[i]);

    for (uint16_t factor : factors)
    {
      for (size_t i = 0; i < nwords; ++i)
        write_le16(output.data() + i * 2, init_pattern(i));

      rs.MultiplyAdd(factor, nwords * 2, input.data(), output.data());

      RefMulTable ref(factor);
      for (size_t i = 0; i < nwords; ++i)
      {
        uint16_t before = init_pattern(i);
        uint16_t got_buf = read_le16(output.data() + i * 2);
        uint16_t got = (uint16_t)(got_buf ^ before);
        uint16_t want = ref.mul(words[i]);
        if (got != want)
        {
          std::cerr << "factor " << hex16(factor) << " * word " << hex16(words[i])
                    << " gave " << hex16(got) << ", expected " << hex16(want)
                    << " (initial " << hex16(before)
                    << ", buffer " << hex16(got_buf) << ")" << std::endl;
          return false;
        }
      }
    }
    return true;
  }

  const size_t nwords = 65536;
  std::cout << "gf16_reference_test: FULL multiply sweep ("
            << (uint64_t)65536 * 65536 << " pairs, " << nthreads
            << " threads)" << std::endl;

  std::vector<u8> input(nwords * 2);
  std::vector<u8> initial(nwords * 2);
  for (size_t i = 0; i < nwords; ++i)
  {
    write_le16(input.data() + i * 2, (uint16_t)i);
    write_le16(initial.data() + i * 2, init_pattern(i));
  }

  std::atomic<bool> failed(false);
  std::mutex err_mutex;
  std::vector<std::thread> workers;
  workers.reserve(nthreads);

  for (unsigned int t = 0; t < nthreads; ++t)
  {
    const unsigned int begin = (unsigned int)(((uint64_t)t * 65536u) / nthreads);
    const unsigned int end = (unsigned int)(((uint64_t)(t + 1) * 65536u) / nthreads);

    workers.emplace_back([&, begin, end]() {
      std::vector<u8> output(nwords * 2);
      for (unsigned int f = begin; f < end; ++f)
      {
        if (failed.load(std::memory_order_relaxed))
          return;

        std::memcpy(output.data(), initial.data(), nwords * 2);
        rs.MultiplyAdd((u16)f, nwords * 2, input.data(), output.data());

        RefMulTable ref((uint16_t)f);
        for (size_t i = 0; i < nwords; ++i)
        {
          uint16_t before = init_pattern(i);
          uint16_t got_buf = read_le16(output.data() + i * 2);
          uint16_t got = (uint16_t)(got_buf ^ before);
          uint16_t want = ref.mul((uint16_t)i);
          if (got != want)
          {
            if (!failed.exchange(true, std::memory_order_relaxed))
            {
              std::lock_guard<std::mutex> lock(err_mutex);
              std::cerr << "factor " << hex16((uint16_t)f)
                        << " * word " << hex16((uint16_t)i)
                        << " gave " << hex16(got) << ", expected " << hex16(want)
                        << " (initial " << hex16(before)
                        << ", buffer " << hex16(got_buf) << ")" << std::endl;
            }
            return;
          }
        }
      }
    });
  }

  for (std::thread &w : workers)
    w.join();

  return !failed.load(std::memory_order_relaxed);
}

bool test_input_constants()
{
  const u32 count = (u32)par2_gf16_ref::kInputConstantCount;
  ReedSolomon<Galois16> rs;
  if (!rs.SetInput(count) || !rs.SetOutput(false, 1) || !rs.Compute(nullptr))
  {
    std::cerr << "input constants: failed to build " << count
              << "-input create matrix" << std::endl;
    return false;
  }

  for (u32 i = 0; i < count; ++i)
  {
    uint16_t got = rs.GetFactor(i, 0);
    uint16_t want = par2_gf16_ref::kInputConstants[i];
    if (got != want)
    {
      std::cerr << "input constant " << i << " gave " << hex16(got)
                << ", expected " << hex16(want) << std::endl;
      return false;
    }
  }

  ReedSolomon<Galois16> too_many;
  if (too_many.SetInput(count + 1))
  {
    std::cerr << "input constants: SetInput(" << (count + 1)
              << ") unexpectedly succeeded" << std::endl;
    return false;
  }

  return true;
}

bool check_create_matrix(u32 in_count, const std::vector<u16> &exponents, const char *label)
{
  ReedSolomon<Galois16> rs;
  if (!rs.SetInput(in_count))
  {
    std::cerr << label << ": SetInput(" << in_count << ") failed" << std::endl;
    return false;
  }
  for (u16 exp : exponents)
  {
    if (!rs.SetOutput(false, exp))
    {
      std::cerr << label << ": SetOutput(" << exp << ") failed" << std::endl;
      return false;
    }
  }
  if (!rs.Compute(nullptr))
  {
    std::cerr << label << ": Compute failed" << std::endl;
    return false;
  }

  for (u32 row = 0; row < (u32)exponents.size(); ++row)
  {
    for (u32 col = 0; col < in_count; ++col)
    {
      uint16_t got = rs.GetFactor(col, row);
      uint16_t want = ref_pow(par2_gf16_ref::kInputConstants[col], exponents[row]);
      if (got != want)
      {
        std::cerr << label << ": create factor at input " << col
                  << ", exp " << exponents[row] << " gave " << hex16(got)
                  << ", expected " << hex16(want) << std::endl;
        return false;
      }
    }
  }
  return true;
}

bool test_create_matrices()
{
  if (!check_create_matrix(1, {0, 1, 65534}, "create edge N=1"))
    return false;
  if (!check_create_matrix(32, {0, 1, 2, 21845, 21846, 65533, 65534}, "create edge N=32"))
    return false;

  std::mt19937 rng(0x43524541u);
  for (int trial = 0; trial < 100; ++trial)
  {
    u32 in_count = 1 + (rng() % 200);
    u32 out_count = 1 + (rng() % std::min<u32>(in_count, 60));
    std::set<u16> exp_set;
    while (exp_set.size() < out_count)
      exp_set.insert((u16)(rng() % 65535));
    std::vector<u16> exponents(exp_set.begin(), exp_set.end());

    std::string label = "create trial " + std::to_string(trial);
    if (!check_create_matrix(in_count, exponents, label.c_str()))
      return false;
  }
  return true;
}

// Verify R * E_used == E_missing using the reference arithmetic.
// Columns of R are surviving inputs (in increasing index order) followed by
// used recovery blocks (in UsedExponents() order).
// Rows 0..missing-1 restore missing inputs; any trailing rows rebuild missing
// recovery blocks.
bool check_repair_matrix(const std::vector<bool> &in_present,
                         const std::vector<u16> &present_exps,
                         const std::vector<u16> &missing_exps,
                         bool expect_success,
                         const char *label)
{
  const u32 in_count = (u32)in_present.size();
  std::vector<u32> present_idx;
  std::vector<u32> missing_idx;
  for (u32 i = 0; i < in_count; ++i)
  {
    if (in_present[i])
      present_idx.push_back(i);
    else
      missing_idx.push_back(i);
  }

  ReedSolomon<Galois16> rs;
  if (!rs.SetInput(in_present))
  {
    std::cerr << label << ": SetInput failed" << std::endl;
    return false;
  }
  for (u16 exp : present_exps)
  {
    if (!rs.SetOutput(true, exp))
    {
      std::cerr << label << ": SetOutput(true, " << exp << ") failed" << std::endl;
      return false;
    }
  }
  for (u16 exp : missing_exps)
  {
    if (!rs.SetOutput(false, exp))
    {
      std::cerr << label << ": SetOutput(false, " << exp << ") failed" << std::endl;
      return false;
    }
  }

  bool ok = rs.Compute(nullptr);
  if (ok != expect_success)
  {
    std::cerr << label << ": Compute returned " << (ok ? "true" : "false")
              << ", expected " << (expect_success ? "true" : "false") << std::endl;
    return false;
  }
  if (!ok)
    return true;

  const std::vector<u16> used_exps = rs.UsedExponents();
  if (used_exps.size() != missing_idx.size())
  {
    std::cerr << label << ": UsedExponents size " << used_exps.size()
              << ", expected " << missing_idx.size() << std::endl;
    return false;
  }
  std::set<u16> present_exp_set(present_exps.begin(), present_exps.end());
  std::set<u16> seen_used;
  for (u16 exp : used_exps)
  {
    if (present_exp_set.find(exp) == present_exp_set.end())
    {
      std::cerr << label << ": UsedExponents contains " << exp
                << ", which was not in present_exps" << std::endl;
      return false;
    }
    if (!seen_used.insert(exp).second)
    {
      std::cerr << label << ": UsedExponents contains duplicate " << exp
                << std::endl;
      return false;
    }
  }

  const u32 num_present = (u32)present_idx.size();
  const u32 num_missing = (u32)missing_idx.size();
  const u32 num_rows = num_missing + (u32)missing_exps.size();

  // Precompute E_used's recovery rows: E_rec[k * in_count + j] = base_j ^ used_exps[k].
  std::vector<uint16_t> rec_rows((size_t)used_exps.size() * in_count);
  for (size_t k = 0; k < used_exps.size(); ++k)
  {
    for (u32 j = 0; j < in_count; ++j)
      rec_rows[k * in_count + j] = ref_pow(par2_gf16_ref::kInputConstants[j], used_exps[k]);
  }

  for (u32 r = 0; r < num_rows; ++r)
  {
    std::vector<uint16_t> prod(in_count, 0);

    // Surviving input columns of E_used are identity rows.
    for (u32 p = 0; p < num_present; ++p)
      prod[present_idx[p]] ^= rs.GetFactor(p, r);

    // Recovery columns of E_used are Vandermonde rows.
    for (u32 k = 0; k < (u32)used_exps.size(); ++k)
    {
      uint16_t factor = rs.GetFactor(num_present + k, r);
      if (factor == 0)
        continue;
      RefMulTable ref(factor);
      const uint16_t *erow = rec_rows.data() + (size_t)k * in_count;
      for (u32 j = 0; j < in_count; ++j)
        prod[j] ^= ref.mul(erow[j]);
    }

    for (u32 j = 0; j < in_count; ++j)
    {
      uint16_t want = 0;
      if (r < num_missing)
        want = (j == missing_idx[r]) ? 1 : 0;
      else
        want = ref_pow(par2_gf16_ref::kInputConstants[j], missing_exps[r - num_missing]);

      if (prod[j] != want)
      {
        std::cerr << label << ": (R * E_used)[" << r << ", " << j
                  << "] gave " << hex16(prod[j]) << ", expected " << hex16(want)
                  << std::endl;
        return false;
      }
    }
  }
  return true;
}

bool test_repair_matrices()
{
  // Known singular case: exponents 0 and 21845 give inputs 0 and 2 identical pairs.
  if (!check_repair_matrix({false, true, false}, {0, 21845}, {}, false,
                           "repair singular {0,21845}"))
    return false;

  // Known zero-pivot case requiring a row swap.
  if (!check_repair_matrix({false, true, false, true, false},
                           {0, 21845, 21846}, {}, true,
                           "repair zero-pivot {0,21845,21846}"))
    return false;

  // Known spare-block fallback replacing exponent 21845 with 21846.
  if (!check_repair_matrix({false, true, false},
                           {0, 21845, 21846}, {}, true,
                           "repair spare fallback {0,21845,21846}"))
    return false;

  // All inputs missing.
  if (!check_repair_matrix({false, false, false, false, false},
                           {0, 1, 2, 3, 4}, {}, true,
                           "repair all missing N=5"))
    return false;

  // Mixed repair: restore missing inputs AND recompute missing recovery blocks.
  if (!check_repair_matrix({true, false, true, false, true},
                           {0, 2, 5}, {1, 3, 4}, true,
                           "repair mixed data+recovery"))
    return false;

  std::mt19937 rng(0x52455041u);
  for (int trial = 0; trial < 200; ++trial)
  {
    u32 in_count = 1 + (rng() % 200);
    u32 max_missing = std::min<u32>(in_count, 60);
    u32 missing_count = 1 + (rng() % max_missing);

    std::vector<bool> in_present(in_count, true);
    u32 placed = 0;
    while (placed < missing_count)
    {
      u32 idx = rng() % in_count;
      if (in_present[idx])
      {
        in_present[idx] = false;
        ++placed;
      }
    }

    // Half the trials include spare recovery blocks; a quarter also recompute
    // missing recovery blocks.
    u32 spare = (trial % 2 == 0) ? (1 + (rng() % 5)) : 0;
    u32 rec_present = missing_count + spare;
    u32 rec_missing = (trial % 4 == 0) ? (1 + (rng() % 4)) : 0;

    std::set<u16> used;
    std::vector<u16> present_exps;
    std::vector<u16> missing_exps;
    while (present_exps.size() < rec_present)
    {
      u16 e = (u16)(rng() % 65535);
      if (used.insert(e).second)
        present_exps.push_back(e);
    }
    while (missing_exps.size() < rec_missing)
    {
      u16 e = (u16)(rng() % 65535);
      if (used.insert(e).second)
        missing_exps.push_back(e);
    }

    std::string label = "repair trial " + std::to_string(trial);
    if (!check_repair_matrix(in_present, present_exps, missing_exps, true, label.c_str()))
      return false;
  }

  return true;
}

bool test_buffers()
{
  const size_t kGuard = 16;
  const u8 kInGuard = 0xa5;
  const u8 kOutGuard = 0x5a;
  const size_t sizes[] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18,
    30, 31, 32, 33, 62, 63, 64, 66, 100
  };
  const size_t in_offsets[] = {0, 1, 2, 3, 5, 7};
  const uint16_t factors[] = {0x0000, 0x0001, 0x00ff, 0xff00, 0x1234, 0x8000, 0xffff};

  ReedSolomon<Galois16> rs;
  std::mt19937 rng(0x42554646u);

  for (uint16_t factor : factors)
  {
    RefMulTable ref(factor);
    for (size_t in_off : in_offsets)
    {
      for (size_t size : sizes)
      {
        for (int nonzero = 0; nonzero < 2; ++nonzero)
        {
          // Keep output 4-byte aligned because InternalProcess accesses it as u32*.
          std::vector<u8> in_backing(kGuard + in_off + size + kGuard, kInGuard);
          std::vector<u8> out_backing(kGuard + size + kGuard, kOutGuard);
          u8 *in_buf = in_backing.data() + kGuard + in_off;
          u8 *out_buf = out_backing.data() + kGuard;

          std::vector<u8> in_copy(size);
          std::vector<u8> out_init(size);
          for (size_t i = 0; i < size; ++i)
          {
            u8 iv = (u8)(rng() & 0xff);
            u8 ov = nonzero ? (u8)(rng() & 0xff) : 0;
            in_buf[i] = iv;
            in_copy[i] = iv;
            out_buf[i] = ov;
            out_init[i] = ov;
          }

          rs.MultiplyAdd(factor, size, in_buf, out_buf);

          // Check input and both guard regions are untouched.
          for (size_t i = 0; i < kGuard + in_off; ++i)
          {
            if (in_backing[i] != kInGuard)
            {
              std::cerr << "buffer input front guard corrupted (size=" << size
                        << ", in_off=" << in_off << ")" << std::endl;
              return false;
            }
          }
          for (size_t i = kGuard + in_off + size; i < in_backing.size(); ++i)
          {
            if (in_backing[i] != kInGuard)
            {
              std::cerr << "buffer input back guard corrupted (size=" << size
                        << ", in_off=" << in_off << ")" << std::endl;
              return false;
            }
          }
          for (size_t i = 0; i < size; ++i)
          {
            if (in_buf[i] != in_copy[i])
            {
              std::cerr << "buffer input modified at byte " << i
                        << " (size=" << size << ", in_off=" << in_off << ")" << std::endl;
              return false;
            }
          }
          for (size_t i = 0; i < kGuard; ++i)
          {
            if (out_backing[i] != kOutGuard || out_backing[kGuard + size + i] != kOutGuard)
            {
              std::cerr << "buffer output guard corrupted (size=" << size
                        << ", in_off=" << in_off << ")" << std::endl;
              return false;
            }
          }

          // Check every complete 16-bit little-endian word.
          const size_t full_words = size / 2;
          for (size_t w = 0; w < full_words; ++w)
          {
            uint16_t word = read_le16(in_copy.data() + w * 2);
            uint16_t before = read_le16(out_init.data() + w * 2);
            uint16_t got_buf = read_le16(out_buf + w * 2);
            uint16_t got = (uint16_t)(got_buf ^ before);
            uint16_t want = ref.mul(word);
            if (got != want)
            {
              std::cerr << "buffer test (size=" << size << ", in_off=" << in_off
                        << ", word index=" << w << "): factor " << hex16(factor)
                        << " * word " << hex16(word) << " gave " << hex16(got)
                        << ", expected " << hex16(want) << std::endl;
              return false;
            }
          }

          // Any trailing odd byte is outside the 16-bit GF words and stays untouched.
          if ((size & 1) && out_buf[size - 1] != out_init[size - 1])
          {
            std::cerr << "buffer trailing odd byte modified (size=" << size
                      << ", in_off=" << in_off << ")" << std::endl;
            return false;
          }
        }
      }
    }
  }

  return true;
}

} // namespace

int main()
{
  if (!test_ref_table())
  {
    std::cerr << "FAILED: test_ref_table" << std::endl;
    return 1;
  }
  if (!test_buffers())
  {
    std::cerr << "FAILED: test_buffers" << std::endl;
    return 1;
  }
  if (!test_input_constants())
  {
    std::cerr << "FAILED: test_input_constants" << std::endl;
    return 1;
  }
  if (!test_create_matrices())
  {
    std::cerr << "FAILED: test_create_matrices" << std::endl;
    return 1;
  }
  if (!test_repair_matrices())
  {
    std::cerr << "FAILED: test_repair_matrices" << std::endl;
    return 1;
  }
  if (!test_multiply_sweep(should_run_full_sweep()))
  {
    std::cerr << "FAILED: test_multiply_sweep" << std::endl;
    return 1;
  }

  std::cout << "SUCCESS: gf16_reference_test complete." << std::endl;
  return 0;
}
