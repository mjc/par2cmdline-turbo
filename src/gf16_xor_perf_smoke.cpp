#include "libpar2internal.h"

#include "parpar/gf16/gf16mul.h"
#include "parpar/gf16/gf16_xor.h"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

namespace {

constexpr size_t kDefaultBytes = 256ull * 1024ull * 1024ull;

struct Scenario {
  const char* name;
  unsigned regions;
  uint16_t coefficients[9];
};

struct RunResult {
  const char* scenario;
  Galois16Methods requestedMethod;
  Galois16Methods resolvedMethod;
  double seconds;
  bool correct;
  bool skipped;
  uint64_t jitSingleCalls;
  uint64_t jitMultiCalls;
};

uint64_t fnv1a64(const void* data, size_t len) {
  const uint8_t* bytes = static_cast<const uint8_t*>(data);
  uint64_t hash = 1469598103934665603ull;
  for (size_t i = 0; i < len; i++) {
    hash ^= bytes[i];
    hash *= 1099511628211ull;
  }
  return hash;
}

void fill_deterministic(std::vector<uint8_t>& data, uint32_t seed) {
  uint32_t x = seed;
  for (size_t i = 0; i < data.size(); i++) {
    x = x * 1664525u + 1013904223u;
    data[i] = static_cast<uint8_t>(x >> 24);
  }
}

bool method_available(Galois16Methods method) {
  if (method == GF16_AUTO || method == GF16_LOOKUP) return true;
  std::vector<Galois16Methods> methods = Galois16Mul::availableMethods(true);
  return std::find(methods.begin(), methods.end(), method) != methods.end();
}

const char* json_bool(bool value) {
  return value ? "true" : "false";
}

bool is_xor_jit_method(Galois16Methods method) {
  return method == GF16_XOR_JIT_AARCH64 ||
         method == GF16_XOR_JIT_SSE2 ||
         method == GF16_XOR_JIT_AVX2 ||
         method == GF16_XOR_JIT_AVX512;
}

size_t align_to(size_t value, size_t stride) {
  return (value + stride - 1) & ~(stride - 1);
}

uint64_t run_scenario_hash(
    Galois16Methods method,
    const Scenario& scenario,
    const std::vector<uint8_t>& src,
    const std::vector<uint8_t>& dst,
    double* seconds,
    uint64_t* jitSingleCalls,
    uint64_t* jitMultiCalls) {
  Galois16Mul gf(method);
  const size_t len = align_to(src.size(), gf.info().stride);

  std::vector<uint8_t> preparedSrc(len, 0);
  std::vector<uint8_t> work(len, 0);
  gf.prepare(preparedSrc.data(), src.data(), src.size());
  if (std::strcmp(scenario.name, "mul") != 0)
    gf.prepare(work.data(), dst.data(), dst.size());

  void* mutScratch = gf.mutScratch_alloc();
  gf16_xor_aarch64_reset_jit_stats();
  auto start = std::chrono::steady_clock::now();
  if (std::strcmp(scenario.name, "mul") == 0) {
    gf.mul(work.data(), preparedSrc.data(), len, scenario.coefficients[0], mutScratch);
  } else {
    if (std::strcmp(scenario.name, "mul_add") == 0) {
      gf.mul_add(work.data(), preparedSrc.data(), len, scenario.coefficients[0], mutScratch);
    } else {
      const void* srcPtrs[9];
      for (unsigned i = 0; i < scenario.regions; i++)
        srcPtrs[i] = preparedSrc.data();
      gf.mul_add_multi(scenario.regions, 0, work.data(), srcPtrs, len, scenario.coefficients, mutScratch);
    }
  }
  auto end = std::chrono::steady_clock::now();
  gf.mutScratch_free(mutScratch);
  gf16_xor_aarch64_get_jit_stats(jitSingleCalls, jitMultiCalls);

  if (seconds)
    *seconds = std::chrono::duration<double>(end - start).count();
  gf.finish(work.data(), len);
  return fnv1a64(work.data(), src.size());
}

bool parse_size(const char* text, size_t* out) {
  char* end = nullptr;
  unsigned long long value = std::strtoull(text, &end, 0);
  if (!text[0] || (end && *end))
    return false;
  *out = static_cast<size_t>(value);
  return true;
}

} // namespace

int main(int argc, char** argv) {
  size_t bytes = kDefaultBytes;
  bool smoke = false;
  bool requireAarch64XorJit = false;
  for (int i = 1; i < argc; i++) {
    if (std::strcmp(argv[i], "--smoke") == 0) {
      smoke = true;
    } else if (std::strcmp(argv[i], "--require-aarch64-xor-jit") == 0) {
      requireAarch64XorJit = true;
    } else if (std::strcmp(argv[i], "--bytes") == 0 && i + 1 < argc) {
      if (!parse_size(argv[++i], &bytes)) {
        std::cerr << "invalid --bytes value" << std::endl;
        return 2;
      }
    } else {
      std::cerr << "usage: " << argv[0] << " [--bytes N] [--smoke] [--require-aarch64-xor-jit]" << std::endl;
      return 2;
    }
  }
  (void)smoke;
  if (requireAarch64XorJit && !method_available(GF16_XOR_JIT_AARCH64)) {
    std::cerr << "required method unavailable: " << Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64) << std::endl;
    return 1;
  }

  const Scenario scenarios[] = {
      {"mul", 1, {0x1234u}},
      {"mul_add", 1, {0xffffu}},
      {"multi2", 2, {0x0001u, 0x2201u}},
      {"multi8", 8, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu}},
      {"multi9", 9, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu, 0x4003u}},
  };
  const Galois16Methods methods[] = {
      GF16_AUTO,
      GF16_XOR_JIT_AARCH64,
      GF16_SHUFFLE_NEON,
      GF16_CLMUL_SHA3,
  };

  std::vector<uint8_t> src(bytes);
  std::vector<uint8_t> dst(bytes);
  fill_deterministic(src, 0x12345678u);
  fill_deterministic(dst, 0x9e3779b9u);

  bool ok = true;
  bool ranAarch64XorJit = false;
  std::vector<RunResult> results;
  for (const Scenario& scenario : scenarios) {
    uint64_t expected = run_scenario_hash(GF16_LOOKUP, scenario, src, dst, nullptr, nullptr, nullptr);
    for (Galois16Methods requestedMethod : methods) {
      if (!method_available(requestedMethod)) {
        results.push_back({scenario.name, requestedMethod, requestedMethod, 0.0, true, true, 0, 0});
        std::cout << "{\"scenario\":\"" << scenario.name
                  << "\",\"method\":\"" << Galois16Mul::methodToText(requestedMethod)
                  << "\",\"bytes\":" << bytes
                  << ",\"result\":\"skipped\"}" << std::endl;
        continue;
      }
      double seconds = 0.0;
      uint64_t jitSingleCalls = 0;
      uint64_t jitMultiCalls = 0;
      uint64_t actual = run_scenario_hash(requestedMethod, scenario, src, dst, &seconds, &jitSingleCalls, &jitMultiCalls);
      Galois16Mul resolved(requestedMethod);
      if (resolved.info().id == GF16_XOR_JIT_AARCH64)
        ranAarch64XorJit = true;
      bool match = actual == expected;
      ok = ok && match;
      results.push_back({scenario.name, requestedMethod, resolved.info().id, seconds, match, false, jitSingleCalls, jitMultiCalls});
      std::cout << "{\"scenario\":\"" << scenario.name
                << "\",\"method\":\"" << Galois16Mul::methodToText(resolved.info().id)
                << "\",\"requested_method\":\"" << Galois16Mul::methodToText(requestedMethod)
                << "\",\"bytes\":" << bytes
                << ",\"seconds\":" << seconds
                << ",\"bytes_per_second\":" << (seconds > 0.0 ? static_cast<double>(bytes) / seconds : 0.0)
                << ",\"jit_single_calls\":" << jitSingleCalls
                << ",\"jit_multi_calls\":" << jitMultiCalls
                << ",\"instructions\":\"unsupported\""
                << ",\"cache_misses\":\"unsupported\""
                << ",\"correct\":" << json_bool(match)
                << ",\"result\":\"" << (match ? "ok" : "mismatch") << "\"}" << std::endl;
    }
  }

  for (const Scenario& scenario : scenarios) {
    const RunResult* xorResult = nullptr;
    const RunResult* bestNonXor = nullptr;
    for (const RunResult& result : results) {
      if (std::strcmp(result.scenario, scenario.name) != 0 || result.skipped || !result.correct)
        continue;
      if (result.resolvedMethod == GF16_XOR_JIT_AARCH64)
        xorResult = &result;
      else if (!is_xor_jit_method(result.resolvedMethod)) {
        if (!bestNonXor || result.seconds < bestNonXor->seconds)
          bestNonXor = &result;
      }
    }
    if (!xorResult || !bestNonXor)
      continue;
    double ratio = xorResult->seconds > 0.0 ? bestNonXor->seconds / xorResult->seconds : 0.0;
    std::cout << "{\"scenario\":\"" << scenario.name
              << "\",\"comparison\":\"aarch64_xor_jit_vs_best_non_xor_jit\""
              << ",\"bytes\":" << bytes
              << ",\"aarch64_xor_jit_seconds\":" << xorResult->seconds
              << ",\"best_non_xor_jit_method\":\"" << Galois16Mul::methodToText(bestNonXor->resolvedMethod) << "\""
              << ",\"best_non_xor_jit_seconds\":" << bestNonXor->seconds
              << ",\"speedup_vs_best_non_xor_jit\":" << ratio
              << ",\"result\":\"comparison\"}" << std::endl;
  }

  if (requireAarch64XorJit && !ranAarch64XorJit) {
    std::cerr << "required method was not executed: " << Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64) << std::endl;
    ok = false;
  }
  return ok ? 0 : 1;
}
