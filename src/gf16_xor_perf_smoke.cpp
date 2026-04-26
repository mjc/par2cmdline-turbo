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

enum class ScenarioKind {
  Mul,
  MulAdd,
  Multi,
  MultiStride,
  MultiPacked,
  MultiPackPf,
};

struct Scenario {
  const char* name;
  ScenarioKind kind;
  unsigned regions;
  uint16_t coefficients[18];
};

struct RunResult {
  const char* scenario;
  Galois16Methods requestedMethod;
  Galois16Methods resolvedMethod;
  double prepareSeconds;
  double kernelSeconds;
  double finishSeconds;
  double totalSeconds;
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
    double* prepareSeconds,
    double* kernelSeconds,
    double* finishSeconds,
    double* totalSeconds,
    uint64_t* jitSingleCalls,
    uint64_t* jitMultiCalls) {
  Galois16Mul gf(method);
  const size_t len = align_to(src.size(), gf.info().stride);

  std::vector<std::vector<uint8_t> > preparedSrcs(scenario.regions ? scenario.regions : 1, std::vector<uint8_t>(len, 0));
  std::vector<uint8_t> work(len, 0);
  std::vector<uint8_t> strideSrc(len * preparedSrcs.size(), 0);
  std::vector<uint8_t> packedSrc(len * preparedSrcs.size(), 0);

  auto prepareStart = std::chrono::steady_clock::now();
  for (unsigned region = 0; region < preparedSrcs.size(); region++) {
    std::vector<uint8_t> regionSrc(src);
    if (region) {
      for (size_t i = 0; i < regionSrc.size(); i++)
        regionSrc[i] = static_cast<uint8_t>(regionSrc[i] + region * 17u + (i & 7u));
    }
    gf.prepare(preparedSrcs[region].data(), regionSrc.data(), regionSrc.size());
    std::memcpy(strideSrc.data() + len * region, preparedSrcs[region].data(), len);
  }
  for (size_t block = 0; block < len; block += gf.info().stride) {
    size_t packedBlock = (block / gf.info().stride) * preparedSrcs.size() * gf.info().stride;
    for (unsigned region = 0; region < preparedSrcs.size(); region++)
      std::memcpy(packedSrc.data() + packedBlock + region * gf.info().stride, preparedSrcs[region].data() + block, gf.info().stride);
  }
  if (scenario.kind != ScenarioKind::Mul)
    gf.prepare(work.data(), dst.data(), dst.size());
  auto prepareEnd = std::chrono::steady_clock::now();

  void* mutScratch = gf.mutScratch_alloc();
  gf16_xor_aarch64_reset_jit_stats();
  auto kernelStart = std::chrono::steady_clock::now();
  if (scenario.kind == ScenarioKind::Mul) {
    gf.mul(work.data(), preparedSrcs[0].data(), len, scenario.coefficients[0], mutScratch);
  } else if (scenario.kind == ScenarioKind::MulAdd) {
    gf.mul_add(work.data(), preparedSrcs[0].data(), len, scenario.coefficients[0], mutScratch);
  } else if (scenario.kind == ScenarioKind::Multi) {
    const void* srcPtrs[18];
    for (unsigned i = 0; i < scenario.regions; i++)
      srcPtrs[i] = preparedSrcs[i].data();
    gf.mul_add_multi(scenario.regions, 0, work.data(), srcPtrs, len, scenario.coefficients, mutScratch);
  } else if (scenario.kind == ScenarioKind::MultiStride) {
    gf.mul_add_multi_stridepf(scenario.regions, len, work.data(), strideSrc.data(), len, scenario.coefficients, mutScratch, strideSrc.data());
  } else if (scenario.kind == ScenarioKind::MultiPacked) {
    gf.mul_add_multi_packed(scenario.regions, scenario.regions, work.data(), packedSrc.data(), len, scenario.coefficients, mutScratch);
  } else if (scenario.kind == ScenarioKind::MultiPackPf) {
    gf.mul_add_multi_packpf(scenario.regions, scenario.regions, work.data(), packedSrc.data(), len, scenario.coefficients, mutScratch, packedSrc.data(), work.data());
  }
  auto kernelEnd = std::chrono::steady_clock::now();
  gf.mutScratch_free(mutScratch);
  gf16_xor_aarch64_get_jit_stats(jitSingleCalls, jitMultiCalls);

  auto finishStart = std::chrono::steady_clock::now();
  gf.finish(work.data(), len);
  auto finishEnd = std::chrono::steady_clock::now();
  if (prepareSeconds)
    *prepareSeconds = std::chrono::duration<double>(prepareEnd - prepareStart).count();
  if (kernelSeconds)
    *kernelSeconds = std::chrono::duration<double>(kernelEnd - kernelStart).count();
  if (finishSeconds)
    *finishSeconds = std::chrono::duration<double>(finishEnd - finishStart).count();
  if (totalSeconds)
    *totalSeconds = std::chrono::duration<double>(prepareEnd - prepareStart).count() +
                    std::chrono::duration<double>(kernelEnd - kernelStart).count() +
                    std::chrono::duration<double>(finishEnd - finishStart).count();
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
  bool extended = false;
  for (int i = 1; i < argc; i++) {
    if (std::strcmp(argv[i], "--smoke") == 0) {
      smoke = true;
    } else if (std::strcmp(argv[i], "--require-aarch64-xor-jit") == 0) {
      requireAarch64XorJit = true;
    } else if (std::strcmp(argv[i], "--extended") == 0) {
      extended = true;
    } else if (std::strcmp(argv[i], "--bytes") == 0 && i + 1 < argc) {
      if (!parse_size(argv[++i], &bytes)) {
        std::cerr << "invalid --bytes value" << std::endl;
        return 2;
      }
    } else {
      std::cerr << "usage: " << argv[0] << " [--bytes N] [--smoke] [--extended] [--require-aarch64-xor-jit]" << std::endl;
      return 2;
    }
  }
  (void)smoke;
  if (requireAarch64XorJit && !method_available(GF16_XOR_JIT_AARCH64)) {
    std::cerr << "required method unavailable: " << Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64) << std::endl;
    return 1;
  }

  std::vector<Scenario> scenarios;
  scenarios.push_back({"mul", ScenarioKind::Mul, 1, {0x1234u}});
  scenarios.push_back({"mul_add", ScenarioKind::MulAdd, 1, {0xffffu}});
  scenarios.push_back({"multi2", ScenarioKind::Multi, 2, {0x0001u, 0x2201u}});
  scenarios.push_back({"multi8", ScenarioKind::Multi, 8, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu}});
  scenarios.push_back({"multi9", ScenarioKind::Multi, 9, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu, 0x4003u}});
  if (extended) {
    scenarios.push_back({"multi2_no_one", ScenarioKind::Multi, 2, {0x1234u, 0x2201u}});
    scenarios.push_back({"multi16", ScenarioKind::Multi, 16, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu, 0x4003u, 0x5111u, 0x6223u, 0x7331u, 0x8443u, 0x9555u, 0xa667u, 0xb779u}});
    scenarios.push_back({"multi18", ScenarioKind::Multi, 18, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu, 0x4003u, 0x5111u, 0x6223u, 0x7331u, 0x8443u, 0x9555u, 0xa667u, 0xb779u, 0xc88bu, 0xd99du}});
    scenarios.push_back({"stride8", ScenarioKind::MultiStride, 8, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu}});
    scenarios.push_back({"packed8", ScenarioKind::MultiPacked, 8, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu}});
    scenarios.push_back({"packpf8", ScenarioKind::MultiPackPf, 8, {0x0001u, 0x100bu, 0x2201u, 0x31u, 0x4455u, 0x7u, 0x88a1u, 0xffffu}});
  }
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
    Scenario expectedScenario = scenario;
    if (expectedScenario.kind == ScenarioKind::MultiStride ||
        expectedScenario.kind == ScenarioKind::MultiPacked ||
        expectedScenario.kind == ScenarioKind::MultiPackPf) {
      expectedScenario.kind = ScenarioKind::Multi;
    }
    uint64_t expected = run_scenario_hash(GF16_LOOKUP, expectedScenario, src, dst, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
    for (Galois16Methods requestedMethod : methods) {
      if (!method_available(requestedMethod)) {
        results.push_back({scenario.name, requestedMethod, requestedMethod, 0.0, 0.0, 0.0, 0.0, true, true, 0, 0});
        std::cout << "{\"scenario\":\"" << scenario.name
                  << "\",\"method\":\"" << Galois16Mul::methodToText(requestedMethod)
                  << "\",\"bytes\":" << bytes
                  << ",\"result\":\"skipped\"}" << std::endl;
        continue;
      }
      double prepareSeconds = 0.0;
      double kernelSeconds = 0.0;
      double finishSeconds = 0.0;
      double totalSeconds = 0.0;
      uint64_t jitSingleCalls = 0;
      uint64_t jitMultiCalls = 0;
      uint64_t actual = run_scenario_hash(requestedMethod, scenario, src, dst, &prepareSeconds, &kernelSeconds, &finishSeconds, &totalSeconds, &jitSingleCalls, &jitMultiCalls);
      Galois16Mul resolved(requestedMethod);
      if (resolved.info().id == GF16_XOR_JIT_AARCH64)
        ranAarch64XorJit = true;
      bool match = actual == expected;
      ok = ok && match;
      results.push_back({scenario.name, requestedMethod, resolved.info().id, prepareSeconds, kernelSeconds, finishSeconds, totalSeconds, match, false, jitSingleCalls, jitMultiCalls});
      std::cout << "{\"scenario\":\"" << scenario.name
                << "\",\"method\":\"" << Galois16Mul::methodToText(resolved.info().id)
                << "\",\"requested_method\":\"" << Galois16Mul::methodToText(requestedMethod)
                << "\",\"bytes\":" << bytes
                << ",\"seconds\":" << kernelSeconds
                << ",\"prepare_seconds\":" << prepareSeconds
                << ",\"kernel_seconds\":" << kernelSeconds
                << ",\"finish_seconds\":" << finishSeconds
                << ",\"total_seconds\":" << totalSeconds
                << ",\"bytes_per_second\":" << (kernelSeconds > 0.0 ? static_cast<double>(bytes) / kernelSeconds : 0.0)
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
        if (!bestNonXor || result.kernelSeconds < bestNonXor->kernelSeconds)
          bestNonXor = &result;
      }
    }
    if (!xorResult || !bestNonXor)
      continue;
    double ratio = xorResult->kernelSeconds > 0.0 ? bestNonXor->kernelSeconds / xorResult->kernelSeconds : 0.0;
    std::cout << "{\"scenario\":\"" << scenario.name
              << "\",\"comparison\":\"aarch64_xor_jit_vs_best_non_xor_jit\""
              << ",\"bytes\":" << bytes
              << ",\"aarch64_xor_jit_seconds\":" << xorResult->kernelSeconds
              << ",\"aarch64_xor_jit_total_seconds\":" << xorResult->totalSeconds
              << ",\"best_non_xor_jit_method\":\"" << Galois16Mul::methodToText(bestNonXor->resolvedMethod) << "\""
              << ",\"best_non_xor_jit_seconds\":" << bestNonXor->kernelSeconds
              << ",\"best_non_xor_jit_total_seconds\":" << bestNonXor->totalSeconds
              << ",\"speedup_vs_best_non_xor_jit\":" << ratio
              << ",\"result\":\"comparison\"}" << std::endl;
  }

  if (requireAarch64XorJit && !ranAarch64XorJit) {
    std::cerr << "required method was not executed: " << Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64) << std::endl;
    ok = false;
  }
  return ok ? 0 : 1;
}
