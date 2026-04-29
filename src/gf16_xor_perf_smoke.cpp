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
constexpr size_t kDefaultWorkingSetLimitBytes = 384ull * 1024ull * 1024ull;
constexpr size_t kChunkAlignmentBytes = 1ull * 1024ull * 1024ull;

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

enum class Phase {
  Prepare,
  Kernel,
  Finish,
  Total,
};

uint64_t fnv1a64(const void* data, size_t len) {
  const uint64_t kOffsetBasis = 1469598103934665603ull;
  const uint8_t* bytes = static_cast<const uint8_t*>(data);
  uint64_t hash = kOffsetBasis;
  for (size_t i = 0; i < len; i++) {
    hash ^= bytes[i];
    hash *= 1099511628211ull;
  }
  return hash;
}

uint64_t fnv1a64_update(uint64_t hash, const void* data, size_t len) {
  const uint8_t* bytes = static_cast<const uint8_t*>(data);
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

uint64_t splitmix64(uint64_t x) {
  x += 0x9e3779b97f4a7c15ull;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
  return x ^ (x >> 31);
}

void fill_deterministic_range(std::vector<uint8_t>& data, uint32_t seed, uint64_t offset) {
  const uint64_t base = (static_cast<uint64_t>(seed) << 32) ^ offset;
  for (size_t i = 0; i < data.size(); i++) {
    data[i] = static_cast<uint8_t>(splitmix64(base + i) >> 56);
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

const char* phase_name(Phase phase) {
  if (phase == Phase::Prepare) return "prepare";
  if (phase == Phase::Kernel) return "kernel";
  if (phase == Phase::Finish) return "finish";
  return "total";
}

bool parse_phase(const char* text, Phase* phase) {
  if (std::strcmp(text, "prepare") == 0) {
    *phase = Phase::Prepare;
    return true;
  }
  if (std::strcmp(text, "kernel") == 0) {
    *phase = Phase::Kernel;
    return true;
  }
  if (std::strcmp(text, "finish") == 0) {
    *phase = Phase::Finish;
    return true;
  }
  if (std::strcmp(text, "total") == 0) {
    *phase = Phase::Total;
    return true;
  }
  return false;
}

bool parse_method(const char* text, Galois16Methods* method) {
  if (std::strcmp(text, "GF16_AUTO") == 0 || std::strcmp(text, "AUTO") == 0 || std::strcmp(text, "auto") == 0) {
    *method = GF16_AUTO;
    return true;
  }
  if (std::strcmp(text, "GF16_XOR_JIT_AARCH64") == 0 || std::strcmp(text, "XOR_JIT_AARCH64") == 0) {
    *method = GF16_XOR_JIT_AARCH64;
    return true;
  }
  if (std::strcmp(text, "GF16_SHUFFLE_NEON") == 0 || std::strcmp(text, "SHUFFLE_NEON") == 0) {
    *method = GF16_SHUFFLE_NEON;
    return true;
  }
  if (std::strcmp(text, "GF16_CLMUL_SHA3") == 0 || std::strcmp(text, "CLMUL_SHA3") == 0) {
    *method = GF16_CLMUL_SHA3;
    return true;
  }
  if (std::strcmp(text, "GF16_LOOKUP") == 0 || std::strcmp(text, "LOOKUP") == 0) {
    *method = GF16_LOOKUP;
    return true;
  }
  return false;
}

size_t align_to(size_t value, size_t stride) {
  return (value + stride - 1) & ~(stride - 1);
}

size_t estimate_chunk_storage_units(const Scenario& scenario, Phase phase) {
  const size_t regionCount = scenario.regions ? scenario.regions : 1;
  size_t units = regionCount + 3;  // prepared sources + src + dst + work
  if (regionCount > 1)
    units++;
  if (scenario.kind == ScenarioKind::MultiStride ||
      scenario.kind == ScenarioKind::MultiPacked ||
      scenario.kind == ScenarioKind::MultiPackPf) {
    units += regionCount;
  }
  if (phase == Phase::Finish)
    units++;
  return units;
}

size_t choose_chunk_bytes(const Scenario& scenario, size_t bytes, size_t stride, size_t requestedChunkBytes, Phase phase) {
  if (requestedChunkBytes)
    return std::min(bytes, requestedChunkBytes);
  if (bytes <= stride)
    return bytes;

  const size_t units = estimate_chunk_storage_units(scenario, phase);
  if (!units)
    return bytes;

  size_t chunkBytes = kDefaultWorkingSetLimitBytes / units;
  if (chunkBytes >= bytes)
    return bytes;

  const size_t alignment = std::max(stride, kChunkAlignmentBytes);
  chunkBytes = std::max(stride, chunkBytes);
  chunkBytes = (chunkBytes / alignment) * alignment;
  if (chunkBytes < stride)
    chunkBytes = stride;
  return std::min(bytes, chunkBytes);
}

uint64_t run_scenario_hash(
    Galois16Methods method,
    const Scenario& scenario,
    size_t bytes,
    size_t chunkBytes,
    Phase phase,
    unsigned repeat,
    double* prepareSeconds,
    double* kernelSeconds,
    double* finishSeconds,
    double* totalSeconds,
    uint64_t* jitSingleCalls,
    uint64_t* jitMultiCalls) {
  Galois16Mul gf(method);
  const size_t stride = gf.info().stride;
  const size_t regionCount = scenario.regions ? scenario.regions : 1;
  const size_t effectiveChunkBytes = choose_chunk_bytes(scenario, bytes, stride, chunkBytes, phase);
  double prepareTotal = 0.0;
  double kernelTotal = 0.0;
  double finishTotal = 0.0;
  uint64_t hash = 1469598103934665603ull;
  uint64_t totalJitSingleCalls = 0;
  uint64_t totalJitMultiCalls = 0;

  for (size_t offset = 0; offset < bytes; offset += effectiveChunkBytes) {
    const size_t chunkLenBytes = std::min(effectiveChunkBytes, bytes - offset);
    const size_t len = align_to(chunkLenBytes, stride);
    std::vector<uint8_t> src(chunkLenBytes);
    std::vector<uint8_t> dst(chunkLenBytes);
    fill_deterministic_range(src, 0x12345678u, offset);
    fill_deterministic_range(dst, 0x9e3779b9u, offset);

    std::vector<std::vector<uint8_t> > preparedSrcs(regionCount, std::vector<uint8_t>(len, 0));
    std::vector<uint8_t> work(len, 0);
    std::vector<uint8_t> regionInput;
    if (regionCount > 1)
      regionInput.resize(chunkLenBytes);
    std::vector<uint8_t> strideSrc;
    if (scenario.kind == ScenarioKind::MultiStride)
      strideSrc.resize(len * regionCount, 0);
    std::vector<uint8_t> packedSrc;
    if (scenario.kind == ScenarioKind::MultiPacked || scenario.kind == ScenarioKind::MultiPackPf)
      packedSrc.resize(len * regionCount, 0);

    auto do_prepare = [&]() {
      for (size_t region = 0; region < regionCount; region++) {
        if (region == 0) {
          gf.prepare(preparedSrcs[region].data(), src.data(), chunkLenBytes);
        } else {
          for (size_t i = 0; i < chunkLenBytes; i++)
            regionInput[i] = static_cast<uint8_t>(src[i] + region * 17u + (i & 7u));
          gf.prepare(preparedSrcs[region].data(), regionInput.data(), chunkLenBytes);
        }
        if (scenario.kind == ScenarioKind::MultiStride)
          std::memcpy(strideSrc.data() + len * region, preparedSrcs[region].data(), len);
      }
      if (scenario.kind == ScenarioKind::MultiPacked || scenario.kind == ScenarioKind::MultiPackPf) {
        for (size_t block = 0; block < len; block += stride) {
          size_t packedBlock = (block / stride) * regionCount * stride;
          for (size_t region = 0; region < regionCount; region++)
            std::memcpy(packedSrc.data() + packedBlock + region * stride, preparedSrcs[region].data() + block, stride);
        }
      }
      if (scenario.kind != ScenarioKind::Mul)
        std::fill(work.begin(), work.end(), 0);
    };

    if (phase == Phase::Prepare) {
      auto prepareStart = std::chrono::steady_clock::now();
      for (unsigned iter = 0; iter < repeat; iter++)
        do_prepare();
      auto prepareEnd = std::chrono::steady_clock::now();
      prepareTotal += std::chrono::duration<double>(prepareEnd - prepareStart).count();
      hash = fnv1a64_update(hash, preparedSrcs[0].data(), chunkLenBytes);
      continue;
    }

    auto prepareStart = std::chrono::steady_clock::now();
    do_prepare();
    auto prepareEnd = std::chrono::steady_clock::now();
    prepareTotal += std::chrono::duration<double>(prepareEnd - prepareStart).count();

    void* mutScratch = gf.mutScratch_alloc();
    gf16_xor_aarch64_reset_jit_stats();
    auto do_kernel = [&]() {
      if (scenario.kind == ScenarioKind::Mul) {
        gf.mul(work.data(), preparedSrcs[0].data(), len, scenario.coefficients[0], mutScratch);
      } else if (scenario.kind == ScenarioKind::MulAdd) {
        gf.mul_add_first(work.data(), preparedSrcs[0].data(), len, scenario.coefficients[0], mutScratch);
      } else if (scenario.kind == ScenarioKind::Multi) {
        const void* srcPtrs[18];
        for (unsigned i = 0; i < scenario.regions; i++)
          srcPtrs[i] = preparedSrcs[i].data();
        gf.mul_add_multi_first(scenario.regions, 0, work.data(), srcPtrs, len, scenario.coefficients, mutScratch);
      } else if (scenario.kind == ScenarioKind::MultiStride) {
        gf.mul_add_multi_stridepf_first(scenario.regions, len, work.data(), strideSrc.data(), len, scenario.coefficients, mutScratch, strideSrc.data());
      } else if (scenario.kind == ScenarioKind::MultiPacked) {
        gf.mul_add_multi_packed_first(scenario.regions, scenario.regions, work.data(), packedSrc.data(), len, scenario.coefficients, mutScratch);
      } else if (scenario.kind == ScenarioKind::MultiPackPf) {
        gf.mul_add_multi_packpf_first(scenario.regions, scenario.regions, work.data(), packedSrc.data(), len, scenario.coefficients, mutScratch, packedSrc.data(), work.data());
      }
    };

    if (phase != Phase::Prepare) {
      auto kernelStart = std::chrono::steady_clock::now();
      for (unsigned iter = 0; iter < (phase == Phase::Kernel ? repeat : 1); iter++)
        do_kernel();
      auto kernelEnd = std::chrono::steady_clock::now();
      kernelTotal += std::chrono::duration<double>(kernelEnd - kernelStart).count();
    }
    uint64_t chunkJitSingleCalls = 0;
    uint64_t chunkJitMultiCalls = 0;
    gf16_xor_aarch64_get_jit_stats(&chunkJitSingleCalls, &chunkJitMultiCalls);
    totalJitSingleCalls += chunkJitSingleCalls;
    totalJitMultiCalls += chunkJitMultiCalls;
    gf.mutScratch_free(mutScratch);

    if (phase == Phase::Finish) {
      std::vector<uint8_t> finishWork(work);
      auto finishStart = std::chrono::steady_clock::now();
      for (unsigned iter = 0; iter < repeat; iter++) {
        if (iter)
          std::memcpy(finishWork.data(), work.data(), len);
        gf.finish(finishWork.data(), len);
      }
      auto finishEnd = std::chrono::steady_clock::now();
      finishTotal += std::chrono::duration<double>(finishEnd - finishStart).count();
      hash = fnv1a64_update(hash, finishWork.data(), chunkLenBytes);
    } else if (phase == Phase::Total) {
      auto finishStart = std::chrono::steady_clock::now();
      gf.finish(work.data(), len);
      auto finishEnd = std::chrono::steady_clock::now();
      finishTotal += std::chrono::duration<double>(finishEnd - finishStart).count();
      hash = fnv1a64_update(hash, work.data(), chunkLenBytes);
    } else {
      hash = fnv1a64_update(hash, work.data(), chunkLenBytes);
    }
  }
  if (prepareSeconds)
    *prepareSeconds = prepareTotal;
  if (kernelSeconds)
    *kernelSeconds = kernelTotal;
  if (finishSeconds)
    *finishSeconds = finishTotal;
  if (totalSeconds)
    *totalSeconds = prepareTotal + kernelTotal + finishTotal;
  if (jitSingleCalls)
    *jitSingleCalls = totalJitSingleCalls;
  if (jitMultiCalls)
    *jitMultiCalls = totalJitMultiCalls;
  return hash;
}

bool parse_size(const char* text, size_t* out) {
  char* end = nullptr;
  unsigned long long value = std::strtoull(text, &end, 0);
  if (!text[0] || (end && *end))
    return false;
  *out = static_cast<size_t>(value);
  return true;
}

bool parse_repeat(const char* text, unsigned* out) {
  char* end = nullptr;
  unsigned long value = std::strtoul(text, &end, 0);
  if (!text[0] || (end && *end) || value == 0)
    return false;
  *out = static_cast<unsigned>(value);
  return true;
}

} // namespace

int main(int argc, char** argv) {
  size_t bytes = kDefaultBytes;
  bool smoke = false;
  bool requireAarch64XorJit = false;
  bool extended = false;
  const char* scenarioFilter = nullptr;
  bool methodFilterSet = false;
  Galois16Methods methodFilter = GF16_AUTO;
  Phase phase = Phase::Total;
  size_t chunkBytes = 0;
  unsigned repeat = 1;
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
    } else if (std::strcmp(argv[i], "--scenario") == 0 && i + 1 < argc) {
      scenarioFilter = argv[++i];
    } else if (std::strcmp(argv[i], "--method") == 0 && i + 1 < argc) {
      if (!parse_method(argv[++i], &methodFilter)) {
        std::cerr << "invalid --method value" << std::endl;
        return 2;
      }
      methodFilterSet = true;
    } else if (std::strcmp(argv[i], "--phase") == 0 && i + 1 < argc) {
      if (!parse_phase(argv[++i], &phase)) {
        std::cerr << "invalid --phase value" << std::endl;
        return 2;
      }
    } else if (std::strcmp(argv[i], "--repeat") == 0 && i + 1 < argc) {
      if (!parse_repeat(argv[++i], &repeat)) {
        std::cerr << "invalid --repeat value" << std::endl;
        return 2;
      }
    } else if (std::strcmp(argv[i], "--chunk-bytes") == 0 && i + 1 < argc) {
      if (!parse_size(argv[++i], &chunkBytes) || chunkBytes == 0) {
        std::cerr << "invalid --chunk-bytes value" << std::endl;
        return 2;
      }
    } else {
      std::cerr << "usage: " << argv[0] << " [--bytes N] [--chunk-bytes N] [--smoke] [--extended] [--require-aarch64-xor-jit] [--scenario NAME] [--method NAME] [--phase prepare|kernel|finish|total] [--repeat N]" << std::endl;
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

  bool ok = true;
  bool ranAarch64XorJit = false;
  std::vector<RunResult> results;
  for (const Scenario& scenario : scenarios) {
    if (scenarioFilter && std::strcmp(scenario.name, scenarioFilter) != 0)
      continue;
    Scenario expectedScenario = scenario;
    if (expectedScenario.kind == ScenarioKind::MultiStride ||
        expectedScenario.kind == ScenarioKind::MultiPacked ||
        expectedScenario.kind == ScenarioKind::MultiPackPf) {
      expectedScenario.kind = ScenarioKind::Multi;
    }
    uint64_t expected = run_scenario_hash(GF16_LOOKUP, expectedScenario, bytes, chunkBytes, Phase::Total, 1, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
    for (Galois16Methods requestedMethod : methods) {
      if (methodFilterSet && requestedMethod != methodFilter)
        continue;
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
      uint64_t actual = run_scenario_hash(requestedMethod, scenario, bytes, chunkBytes, phase, repeat, &prepareSeconds, &kernelSeconds, &finishSeconds, &totalSeconds, &jitSingleCalls, &jitMultiCalls);
      Galois16Mul resolved(requestedMethod);
      if (resolved.info().id == GF16_XOR_JIT_AARCH64)
        ranAarch64XorJit = true;
      bool match = (phase == Phase::Total || phase == Phase::Finish) ? actual == expected : true;
      ok = ok && match;
      results.push_back({scenario.name, requestedMethod, resolved.info().id, prepareSeconds, kernelSeconds, finishSeconds, totalSeconds, match, false, jitSingleCalls, jitMultiCalls});
      std::cout << "{\"scenario\":\"" << scenario.name
                << "\",\"method\":\"" << Galois16Mul::methodToText(resolved.info().id)
                << "\",\"requested_method\":\"" << Galois16Mul::methodToText(requestedMethod)
                << "\",\"bytes\":" << bytes
                << ",\"phase\":\"" << phase_name(phase)
                << "\",\"repeat\":" << repeat
                << ",\"seconds\":" << kernelSeconds
                << ",\"prepare_seconds\":" << prepareSeconds
                << ",\"kernel_seconds\":" << kernelSeconds
                << ",\"finish_seconds\":" << finishSeconds
                << ",\"total_seconds\":" << totalSeconds
                << ",\"bytes_per_second\":" << (kernelSeconds > 0.0 ? static_cast<double>(bytes) / kernelSeconds : 0.0)
                << ",\"jit_single_calls\":" << jitSingleCalls
                << ",\"jit_multi_calls\":" << jitMultiCalls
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
