#include "libpar2internal.h"

#include "parpar/gf16/controller_cpu.h"
#include "parpar/gf16/gf16_global.h"
#include "parpar/gf16/gf16mul.h"
#include "parpar/gf16/gf16_xor.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>

namespace {

constexpr size_t kBlockBytes = 256;
constexpr size_t kWords = 128;

uint16_t gf16_mul_ref(uint16_t a, uint16_t b) {
  uint16_t result = 0;
  while (b) {
    if (b & 1) result ^= a;
    b >>= 1;
    a = GF16_MULTBY_TWO(a);
  }
  return result;
}

bool require(bool cond, const char* msg) {
  if (!cond) {
    std::cerr << msg << std::endl;
    return false;
  }
  return true;
}

std::vector<uint8_t> make_block() {
  std::vector<uint8_t> data(kBlockBytes);
  uint32_t x = 0x12345678u;
  for (size_t i = 0; i < data.size(); i++) {
    x = x * 1664525u + 1013904223u;
    data[i] = static_cast<uint8_t>(x >> 24);
  }
  return data;
}

std::vector<uint8_t> make_bytes(size_t size) {
  std::vector<uint8_t> data(size);
  uint32_t x = 0x9e3779b9u;
  for (size_t i = 0; i < data.size(); i++) {
    x = x * 1103515245u + 12345u;
    data[i] = static_cast<uint8_t>(x >> 16);
  }
  return data;
}

size_t align_to_block(size_t value) {
  return (value + kBlockBytes - 1) & ~(kBlockBytes - 1);
}

#if defined(__aarch64__)
bool aarch64_xor_jit_runtime_available() {
  return gf16_xor_available_aarch64 != 0;
}

bool aarch64_xor_jit_method_available() {
  auto methods = Galois16Mul::availableMethods(false);
  return std::find(methods.begin(), methods.end(), GF16_XOR_JIT_AARCH64) != methods.end();
}

Galois16Methods aarch64_clmul_control_method() {
  auto methods = Galois16Mul::availableMethods(false);
  const Galois16Methods candidates[] = {GF16_CLMUL_SHA3, GF16_CLMUL_NEON, GF16_CLMUL_SVE2};
  for (size_t i = 0; i < sizeof(candidates) / sizeof(candidates[0]); i++) {
    if (std::find(methods.begin(), methods.end(), candidates[i]) != methods.end())
      return candidates[i];
  }
  return GF16_AUTO;
}
#endif

void ref_xor_prepare_block(uint8_t* dst, const uint8_t* src) {
  std::memset(dst, 0, kBlockBytes);
  const uint16_t* in = reinterpret_cast<const uint16_t*>(src);
  uint16_t* out = reinterpret_cast<uint16_t*>(dst);
  for (unsigned group = 0; group < 8; group++) {
    for (unsigned word = 0; word < 16; word++) {
      uint16_t value = in[group * 16 + word];
      uint16_t wordMask = static_cast<uint16_t>(1u << word);
      for (unsigned bit = 0; bit < 16; bit++) {
        if (value & static_cast<uint16_t>(1u << (15 - bit)))
          out[bit * 8 + group] |= wordMask;
      }
    }
  }
}

void ref_xor_prepare(uint8_t* dst, const uint8_t* src, size_t srcLen) {
  size_t fullLen = srcLen - (srcLen % kBlockBytes);
  for (size_t offset = 0; offset < fullLen; offset += kBlockBytes)
    ref_xor_prepare_block(dst + offset, src + offset);
  if (srcLen != fullLen) {
    uint8_t block[kBlockBytes] = {0};
    std::memcpy(block, src + fullLen, srcLen - fullLen);
    ref_xor_prepare_block(dst + fullLen, block);
  }
}

void ref_xor_finish_block(uint8_t* dst, const uint8_t* src) {
  const uint16_t* in = reinterpret_cast<const uint16_t*>(src);
  uint16_t* out = reinterpret_cast<uint16_t*>(dst);
  for (unsigned group = 0; group < 8; group++) {
    for (unsigned word = 0; word < 16; word++) {
      uint16_t wordMask = static_cast<uint16_t>(1u << word);
      uint16_t value = 0;
      for (unsigned bit = 0; bit < 16; bit++) {
        value <<= 1;
        value |= !!(in[bit * 8 + group] & wordMask);
      }
      out[group * 16 + word] = value;
    }
  }
}

void ref_xor_finish(uint8_t* dst, const uint8_t* src, size_t len) {
  for (size_t offset = 0; offset < len; offset += kBlockBytes)
    ref_xor_finish_block(dst + offset, src + offset);
}

bool test_prepare_finish_against_scalar_reference() {
#if defined(__aarch64__)
  const size_t sizes[] = {1, 31, kBlockBytes, kBlockBytes + 73, 2 * kBlockBytes};
  for (size_t sizeIndex = 0; sizeIndex < sizeof(sizes) / sizeof(sizes[0]); sizeIndex++) {
    size_t srcLen = sizes[sizeIndex];
    size_t preparedLen = align_to_block(srcLen);
    std::vector<std::vector<uint8_t> > cases;
    cases.push_back(std::vector<uint8_t>(srcLen, 0));
    cases.push_back(std::vector<uint8_t>(srcLen, 0xff));
    cases.push_back(make_bytes(srcLen));
    for (size_t bit = 0; bit < srcLen * 8 && bit < 64; bit++) {
      std::vector<uint8_t> walking(srcLen, 0);
      walking[bit >> 3] = static_cast<uint8_t>(1u << (bit & 7));
      cases.push_back(walking);
    }

    for (size_t caseIndex = 0; caseIndex < cases.size(); caseIndex++) {
      std::vector<uint8_t> expectedPrepared(preparedLen, 0);
      std::vector<uint8_t> actualPrepared(preparedLen, 0);
      ref_xor_prepare(expectedPrepared.data(), cases[caseIndex].data(), srcLen);
      gf16_xor_prepare_aarch64(actualPrepared.data(), cases[caseIndex].data(), srcLen);
      if (!require(actualPrepared == expectedPrepared, "AArch64 XOR prepare should match scalar transform reference")) return false;

      std::vector<uint8_t> expectedFinished(preparedLen, 0);
      std::vector<uint8_t> actualFinished = actualPrepared;
      ref_xor_finish(expectedFinished.data(), expectedPrepared.data(), preparedLen);
      gf16_xor_finish_aarch64(actualFinished.data(), preparedLen);
      if (!require(actualFinished == expectedFinished, "AArch64 XOR finish should match scalar transform reference")) return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_prepare_finish_roundtrip() {
#if defined(__aarch64__)
  auto src = make_block();
  auto prepared = src;
  gf16_xor_prepare_aarch64(prepared.data(), src.data(), prepared.size());
  gf16_xor_finish_aarch64(prepared.data(), prepared.size());
  return require(prepared == src, "gf16_xor_prepare/finish round-trip failed");
#else
  return true;
#endif
}

bool test_lane_order() {
#if defined(__aarch64__)
  std::vector<uint16_t> words(kWords, 0);
  words[0] = 0x8000u;
  std::vector<uint8_t> prepared(kBlockBytes);
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[0] == 0x01u, "MSB should map to lane 0 / byte 0 / bit 0")) return false;
  for (size_t i = 1; i < prepared.size(); i++) {
    if (!require(prepared[i] == 0, "unexpected extra bits in prepared output")) return false;
  }

  std::fill(words.begin(), words.end(), 0);
  words[7] = 0x0001u;
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[15*16] == 0x80u, "LSB should map to lane 15 / byte 0 / bit 7")) return false;
  return true;
#else
  return true;
#endif
}

bool test_dependency_builder() {
#if defined(__aarch64__)
  const uint16_t coeffs[] = {0x0u, 0x1u, 0x2u, 0x31u, 0x1234u, 0xbadu, 0xffffu};
  for (uint16_t coeff : coeffs) {
    uint16_t masks[GF16_XOR_AARCH64_LANES];
    uint16_t calcMasks[GF16_XOR_AARCH64_LANES];
    gf16_xor_aarch64_build_masks(coeff, masks);
    gf16_xor_aarch64_calc_masks(coeff, calcMasks);
    for (unsigned lane = 0; lane < GF16_XOR_AARCH64_LANES; lane++) {
      if (!require(masks[lane] == calcMasks[lane], "generated masks should match the scalar dependency builder")) return false;
    }
    for (unsigned inBit = 0; inBit < 16; inBit++) {
      unsigned srcLane = 15 - inBit;
      uint16_t product = gf16_mul_ref(static_cast<uint16_t>(1u << inBit), coeff);
      for (unsigned outBit = 0; outBit < 16; outBit++) {
        unsigned dstLane = 15 - outBit;
        unsigned actual = (masks[dstLane] >> srcLane) & 1u;
        unsigned expected = (product >> outBit) & 1u;
        if (!require(actual == expected, "dependency builder produced the wrong bit matrix")) return false;
      }
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_replace_word() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  std::vector<uint8_t> prepared(kBlockBytes, 0);
  uint16_t oldValue = gf16_xor16_replace_word_aarch64(prepared.data(), 9, 0xa55au);
  if (!require(oldValue == 0, "replace_word should return previous value")) return false;
  oldValue = gf16_xor16_replace_word_aarch64(prepared.data(), 9, 0x1234u);
  if (!require(oldValue == 0xa55au, "replace_word should return overwritten value")) return false;
  oldValue = gf16_xor16_replace_word_aarch64(prepared.data(), 31, 0xbeefu);
  if (!require(oldValue == 0, "replace_word should return zero for a previously unset word")) return false;

  std::vector<uint16_t> expectedWords(kWords, 0);
  expectedWords[9] = 0x1234u;
  expectedWords[31] = 0xbeefu;
  std::vector<uint8_t> expectedPrepared(kBlockBytes, 0);
  gf16_xor_prepare_aarch64(expectedPrepared.data(), expectedWords.data(), expectedPrepared.size());
  if (!require(prepared == expectedPrepared, "replace_word transform layout should match prepare output")) return false;

  gf16_xor_finish_aarch64(prepared.data(), prepared.size());
  auto* words = reinterpret_cast<const uint16_t*>(prepared.data());
  if (!require(words[9] == 0x1234u, "replace_word should update the requested logical word")) return false;
  if (!require(words[31] == 0xbeefu, "replace_word should update a second logical word")) return false;
  for (size_t i = 0; i < kWords; i++) {
    if (i == 9 || i == 31) continue;
    if (!require(words[i] == 0, "replace_word should not disturb other words")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_mul_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto srcBytes = make_block();
  std::vector<uint16_t> srcWords(kWords);
  std::memcpy(srcWords.data(), srcBytes.data(), srcBytes.size());

  auto preparedSrc = srcBytes;
  std::vector<uint8_t> preparedDst(kBlockBytes, 0);
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_jit_mul_aarch64(nullptr, preparedDst.data(), preparedSrc.data(), preparedDst.size(), 0x1234u, nullptr);
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    if (!require(outWords[i] == gf16_mul_ref(srcWords[i], 0x1234u), "_mul mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_mul_insitu_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto srcBytes = make_block();
  std::vector<uint16_t> srcWords(kWords);
  std::memcpy(srcWords.data(), srcBytes.data(), srcBytes.size());

  auto prepared = srcBytes;
  gf16_xor_prepare_aarch64(prepared.data(), srcBytes.data(), prepared.size());
  gf16_xor_jit_mul_aarch64(nullptr, prepared.data(), prepared.data(), prepared.size(), 0x1101u, nullptr);
  gf16_xor_finish_aarch64(prepared.data(), prepared.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(prepared.data());
  for (size_t i = 0; i < kWords; i++) {
    if (!require(outWords[i] == gf16_mul_ref(srcWords[i], 0x1101u), "in-situ _mul mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_matches_reference() {
#if defined(__aarch64__)
  auto srcBytes = make_block();
  auto dstBytes = make_block();
  std::reverse(dstBytes.begin(), dstBytes.end());

  std::vector<uint16_t> srcWords(kWords);
  std::vector<uint16_t> dstWords(kWords);
  std::memcpy(srcWords.data(), srcBytes.data(), srcBytes.size());
  std::memcpy(dstWords.data(), dstBytes.data(), dstBytes.size());

  auto preparedSrc = srcBytes;
  auto preparedDst = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(preparedDst.data(), dstBytes.data(), preparedDst.size());
  gf16_xor_jit_muladd_aarch64(nullptr, preparedDst.data(), preparedSrc.data(), preparedDst.size(), 0xbadu, nullptr);
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    if (!require(outWords[i] == static_cast<uint16_t>(dstWords[i] ^ gf16_mul_ref(srcWords[i], 0xbadu)), "_mul_add mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_coefficient_one_matches_xor() {
#if defined(__aarch64__)
  auto srcBytes = make_block();
  auto dstBytes = make_block();
  std::reverse(dstBytes.begin(), dstBytes.end());

  std::vector<uint16_t> srcWords(kWords);
  std::vector<uint16_t> dstWords(kWords);
  std::memcpy(srcWords.data(), srcBytes.data(), srcBytes.size());
  std::memcpy(dstWords.data(), dstBytes.data(), dstBytes.size());

  auto preparedSrc = srcBytes;
  auto preparedDst = dstBytes;
  auto preparedPfDst = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(preparedDst.data(), dstBytes.data(), preparedDst.size());
  gf16_xor_prepare_aarch64(preparedPfDst.data(), dstBytes.data(), preparedPfDst.size());

  gf16_xor_jit_muladd_aarch64(nullptr, preparedDst.data(), preparedSrc.data(), preparedDst.size(), 1, nullptr);
  gf16_xor_jit_muladd_prefetch_aarch64(nullptr, preparedPfDst.data(), preparedSrc.data(), preparedPfDst.size(), 1, nullptr, preparedSrc.data());
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());
  gf16_xor_finish_aarch64(preparedPfDst.data(), preparedPfDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  auto* outPfWords = reinterpret_cast<const uint16_t*>(preparedPfDst.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = static_cast<uint16_t>(dstWords[i] ^ srcWords[i]);
    if (!require(outWords[i] == expected, "_mul_add coefficient 1 should reduce to XOR/add")) return false;
    if (!require(outPfWords[i] == expected, "_mul_add_pf coefficient 1 should reduce to XOR/add")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_mul_coefficient_one_matches_copy() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_runtime_available()) return true;
  auto srcBytes = make_bytes(2 * kBlockBytes);
  auto preparedSrc = srcBytes;
  auto direct = srcBytes;
  auto jit = srcBytes;
  auto insitu = srcBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "_mul coefficient-one mutScratch should allocate")) return false;

  gf16_xor_jit_mul_aarch64(nullptr, direct.data(), preparedSrc.data(), direct.size(), 1, nullptr);
  gf16_xor_jit_mul_aarch64(nullptr, jit.data(), preparedSrc.data(), jit.size(), 1, mutScratch);
  gf16_xor_prepare_aarch64(insitu.data(), srcBytes.data(), insitu.size());
  gf16_xor_jit_mul_aarch64(nullptr, insitu.data(), insitu.data(), insitu.size(), 1, mutScratch);
  gf16_xor_jit_uninit_aarch64(mutScratch);

  if (!require(direct == preparedSrc, "_mul coefficient one should copy transformed source in direct path")) return false;
  if (!require(jit == preparedSrc, "_mul coefficient one should copy transformed source in JIT path")) return false;
  if (!require(insitu == preparedSrc, "in-situ _mul coefficient one should preserve transformed source")) return false;
  return true;
#else
  return true;
#endif
}

bool test_coefficient_zero_paths() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto srcBytes = make_bytes(2 * kBlockBytes);
  auto dstBytes = make_bytes(2 * kBlockBytes);
  auto preparedSrc = srcBytes;
  auto mulOut = dstBytes;
  auto mulAddOut = dstBytes;
  auto mulAddPfOut = dstBytes;
  auto multiOut = dstBytes;
  auto strideOut = dstBytes;
  auto packedOut = dstBytes;
  auto packpfOut = dstBytes;
  auto mixedZeroOut = dstBytes;
  auto mixedNonzeroOut = dstBytes;

  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(mulOut.data(), dstBytes.data(), mulOut.size());
  gf16_xor_prepare_aarch64(mulAddOut.data(), dstBytes.data(), mulAddOut.size());
  gf16_xor_prepare_aarch64(mulAddPfOut.data(), dstBytes.data(), mulAddPfOut.size());
  gf16_xor_prepare_aarch64(multiOut.data(), dstBytes.data(), multiOut.size());
  gf16_xor_prepare_aarch64(strideOut.data(), dstBytes.data(), strideOut.size());
  gf16_xor_prepare_aarch64(packedOut.data(), dstBytes.data(), packedOut.size());
  gf16_xor_prepare_aarch64(packpfOut.data(), dstBytes.data(), packpfOut.size());
  gf16_xor_prepare_aarch64(mixedZeroOut.data(), dstBytes.data(), mixedZeroOut.size());
  gf16_xor_prepare_aarch64(mixedNonzeroOut.data(), dstBytes.data(), mixedNonzeroOut.size());

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "coefficient-zero mutScratch should allocate")) return false;

  gf16_xor_jit_mul_aarch64(nullptr, mulOut.data(), preparedSrc.data(), mulOut.size(), 0, mutScratch);
  for (uint8_t value : mulOut) {
    if (!require(value == 0, "_mul coefficient zero should clear transformed output")) {
      gf16_xor_jit_uninit_aarch64(mutScratch);
      return false;
    }
  }

  auto expectedNoOp = mulAddOut;
  gf16_xor_jit_muladd_aarch64(nullptr, mulAddOut.data(), preparedSrc.data(), mulAddOut.size(), 0, mutScratch);
  if (!require(mulAddOut == expectedNoOp, "_mul_add coefficient zero should leave transformed destination unchanged")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  expectedNoOp = mulAddPfOut;
  gf16_xor_jit_muladd_prefetch_aarch64(nullptr, mulAddPfOut.data(), preparedSrc.data(), mulAddPfOut.size(), 0, mutScratch, preparedSrc.data());
  if (!require(mulAddPfOut == expectedNoOp, "_mul_add_pf coefficient zero should leave transformed destination unchanged")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  const void* srcPtrs[2] = {preparedSrc.data(), preparedSrc.data()};
  const uint16_t coeffs[2] = {0, 0};
  expectedNoOp = multiOut;
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiOut.data(), srcPtrs, multiOut.size(), coeffs, mutScratch);
  if (!require(multiOut == expectedNoOp, "_mul_add_multi zero coefficients should leave transformed destination unchanged")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  std::vector<uint8_t> preparedStride(2 * preparedSrc.size());
  std::memcpy(preparedStride.data(), preparedSrc.data(), preparedSrc.size());
  std::memcpy(preparedStride.data() + preparedSrc.size(), preparedSrc.data(), preparedSrc.size());
  std::vector<uint8_t> preparedPacked(2 * preparedSrc.size());
  for (size_t block = 0; block < preparedSrc.size(); block += kBlockBytes) {
    size_t packedOffset = (block / kBlockBytes) * 2 * kBlockBytes;
    std::memcpy(preparedPacked.data() + packedOffset, preparedSrc.data() + block, kBlockBytes);
    std::memcpy(preparedPacked.data() + packedOffset + kBlockBytes, preparedSrc.data() + block, kBlockBytes);
  }
  expectedNoOp = strideOut;
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, preparedSrc.size(), strideOut.data(), preparedStride.data(), strideOut.size(), coeffs, mutScratch, preparedStride.data());
  if (!require(strideOut == expectedNoOp, "_mul_add_multi_stridepf zero coefficients should leave transformed destination unchanged")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }
  expectedNoOp = packedOut;
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, packedOut.data(), preparedPacked.data(), packedOut.size(), coeffs, mutScratch);
  if (!require(packedOut == expectedNoOp, "_mul_add_multi_packed zero coefficients should leave transformed destination unchanged")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }
  expectedNoOp = packpfOut;
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, packpfOut.data(), preparedPacked.data(), packpfOut.size(), coeffs, mutScratch, preparedPacked.data(), packpfOut.data());
  if (!require(packpfOut == expectedNoOp, "_mul_add_multi_packpf zero coefficients should leave transformed destination unchanged")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  const uint16_t mixedCoeffs[2] = {0, 0x2201u};
  const uint16_t nonzeroCoeffs[1] = {0x2201u};
  const void* nonzeroSrcPtrs[1] = {preparedSrc.data()};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, mixedZeroOut.data(), srcPtrs, mixedZeroOut.size(), mixedCoeffs, mutScratch);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 1, 0, mixedNonzeroOut.data(), nonzeroSrcPtrs, mixedNonzeroOut.size(), nonzeroCoeffs, nullptr);
  gf16_xor_jit_uninit_aarch64(mutScratch);
  if (!require(mixedZeroOut == mixedNonzeroOut, "_mul_add_multi should skip zero coefficients while applying nonzero coefficients")) return false;
  return true;
#else
  return true;
#endif
}

bool test_runtime_scratch_matches_direct_path() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  void* runtimeScratch = gf16_xor_jit_init_aarch64(GF16_POLYNOMIAL, GF16_XOR_JIT_STRAT_NONE);
  if (!require(runtimeScratch != nullptr, "runtime AArch64 XOR scratch should allocate")) return false;

  auto srcBytes = make_bytes(3 * kBlockBytes);
  auto dstBytes = make_bytes(3 * kBlockBytes);
  std::rotate(dstBytes.begin(), dstBytes.begin() + 37, dstBytes.end());

  auto preparedSrc = srcBytes;
  auto preparedMulDirect = srcBytes;
  auto preparedMulScratch = srcBytes;
  auto preparedApplyDirect = dstBytes;
  auto preparedApplyScratch = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(preparedMulDirect.data(), srcBytes.data(), preparedMulDirect.size());
  gf16_xor_prepare_aarch64(preparedMulScratch.data(), srcBytes.data(), preparedMulScratch.size());
  gf16_xor_prepare_aarch64(preparedApplyDirect.data(), dstBytes.data(), preparedApplyDirect.size());
  gf16_xor_prepare_aarch64(preparedApplyScratch.data(), dstBytes.data(), preparedApplyScratch.size());

  gf16_xor_jit_mul_aarch64(nullptr, preparedMulDirect.data(), preparedSrc.data(), preparedMulDirect.size(), 0x1234u, nullptr);
  gf16_xor_jit_mul_aarch64(runtimeScratch, preparedMulScratch.data(), preparedSrc.data(), preparedMulScratch.size(), 0x1234u, nullptr);
  if (!require(preparedMulScratch == preparedMulDirect, "runtime scratch _mul path should match direct builder path")) {
    ALIGN_FREE(runtimeScratch);
    return false;
  }

  gf16_xor_jit_muladd_aarch64(nullptr, preparedApplyDirect.data(), preparedSrc.data(), preparedApplyDirect.size(), 0x4455u, nullptr);
  gf16_xor_jit_muladd_aarch64(runtimeScratch, preparedApplyScratch.data(), preparedSrc.data(), preparedApplyScratch.size(), 0x4455u, nullptr);
  if (!require(preparedApplyScratch == preparedApplyDirect, "runtime scratch _mul_add path should match direct builder path")) {
    ALIGN_FREE(runtimeScratch);
    return false;
  }

  auto src0 = make_bytes(3 * kBlockBytes);
  auto src1 = make_bytes(3 * kBlockBytes);
  std::reverse(src1.begin(), src1.end());
  auto multiDstBytes = make_bytes(3 * kBlockBytes);
  auto multiDstDirect = multiDstBytes;
  auto multiDstScratch = multiDstBytes;
  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
  gf16_xor_prepare_aarch64(multiDstDirect.data(), multiDstBytes.data(), multiDstDirect.size());
  gf16_xor_prepare_aarch64(multiDstScratch.data(), multiDstBytes.data(), multiDstScratch.size());
  const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
  const uint16_t coeffs[2] = {0x100bu, 0x2201u};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiDstDirect.data(), srcPtrs, multiDstDirect.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(runtimeScratch, 2, 0, multiDstScratch.data(), srcPtrs, multiDstScratch.size(), coeffs, nullptr);
  if (!require(multiDstScratch == multiDstDirect, "runtime scratch multi path should match direct builder path")) {
    ALIGN_FREE(runtimeScratch);
    return false;
  }

  ALIGN_FREE(runtimeScratch);
  return true;
#else
  return true;
#endif
}

bool test_single_region_mutscratch_matches_direct_path() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_runtime_available()) return true;
  auto srcBytes = make_bytes(kBlockBytes * 3);
  auto dstBytes = make_bytes(kBlockBytes * 3);
  std::rotate(dstBytes.begin(), dstBytes.begin() + 23, dstBytes.end());

  auto preparedSrc = srcBytes;
  auto preparedMulDirect = srcBytes;
  auto preparedMulJit = srcBytes;
  auto preparedMulInsituDirect = srcBytes;
  auto preparedMulInsituJit = srcBytes;
  auto preparedApplyDirect = dstBytes;
  auto preparedApplyJit = dstBytes;
  auto preparedApplyPfDirect = dstBytes;
  auto preparedApplyPfJit = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(preparedMulDirect.data(), srcBytes.data(), preparedMulDirect.size());
  gf16_xor_prepare_aarch64(preparedMulJit.data(), srcBytes.data(), preparedMulJit.size());
  gf16_xor_prepare_aarch64(preparedMulInsituDirect.data(), srcBytes.data(), preparedMulInsituDirect.size());
  gf16_xor_prepare_aarch64(preparedMulInsituJit.data(), srcBytes.data(), preparedMulInsituJit.size());
  gf16_xor_prepare_aarch64(preparedApplyDirect.data(), dstBytes.data(), preparedApplyDirect.size());
  gf16_xor_prepare_aarch64(preparedApplyJit.data(), dstBytes.data(), preparedApplyJit.size());
  gf16_xor_prepare_aarch64(preparedApplyPfDirect.data(), dstBytes.data(), preparedApplyPfDirect.size());
  gf16_xor_prepare_aarch64(preparedApplyPfJit.data(), dstBytes.data(), preparedApplyPfJit.size());

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "single-region mutScratch should allocate")) return false;

  gf16_xor_jit_mul_aarch64(nullptr, preparedMulDirect.data(), preparedSrc.data(), preparedMulDirect.size(), 0x1234u, nullptr);
  gf16_xor_jit_mul_aarch64(nullptr, preparedMulJit.data(), preparedSrc.data(), preparedMulJit.size(), 0x1234u, mutScratch);
  if (!require(preparedMulJit == preparedMulDirect, "mutScratch _mul path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_mul_aarch64(nullptr, preparedMulInsituDirect.data(), preparedMulInsituDirect.data(), preparedMulInsituDirect.size(), 0x1234u, nullptr);
  gf16_xor_jit_mul_aarch64(nullptr, preparedMulInsituJit.data(), preparedMulInsituJit.data(), preparedMulInsituJit.size(), 0x1234u, mutScratch);
  if (!require(preparedMulInsituJit == preparedMulInsituDirect, "in-situ mutScratch _mul should match direct fallback semantics")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_muladd_aarch64(nullptr, preparedApplyDirect.data(), preparedSrc.data(), preparedApplyDirect.size(), 0x4455u, nullptr);
  gf16_xor_jit_muladd_aarch64(nullptr, preparedApplyJit.data(), preparedSrc.data(), preparedApplyJit.size(), 0x4455u, mutScratch);
  if (!require(preparedApplyJit == preparedApplyDirect, "mutScratch _mul_add path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_muladd_prefetch_aarch64(nullptr, preparedApplyPfDirect.data(), preparedSrc.data(), preparedApplyPfDirect.size(), 0x4455u, nullptr, preparedSrc.data());
  gf16_xor_jit_muladd_prefetch_aarch64(nullptr, preparedApplyPfJit.data(), preparedSrc.data(), preparedApplyPfJit.size(), 0x4455u, mutScratch, preparedSrc.data());
  if (!require(preparedApplyPfJit == preparedApplyPfDirect, "mutScratch _mul_add_prefetch path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_single_region_jit_reuse_after_multi() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_runtime_available()) return true;
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "single-region JIT reuse mutScratch should allocate")) return false;

  auto srcA = make_bytes(3 * kBlockBytes);
  auto srcB = make_bytes(3 * kBlockBytes);
  auto dst = make_bytes(3 * kBlockBytes);
  std::rotate(srcA.begin(), srcA.begin() + 9, srcA.end());
  std::rotate(srcB.begin(), srcB.begin() + 21, srcB.end());
  std::reverse(dst.begin(), dst.end());

  auto preparedSrcA = srcA;
  auto preparedSrcB = srcB;
  gf16_xor_prepare_aarch64(preparedSrcA.data(), srcA.data(), preparedSrcA.size());
  gf16_xor_prepare_aarch64(preparedSrcB.data(), srcB.data(), preparedSrcB.size());

  {
    auto warmDst = dst;
    gf16_xor_prepare_aarch64(warmDst.data(), dst.data(), warmDst.size());
    gf16_xor_jit_muladd_aarch64(nullptr, warmDst.data(), preparedSrcA.data(), warmDst.size(), 0x1234u, mutScratch);
  }

  {
    auto multiDst = dst;
    gf16_xor_prepare_aarch64(multiDst.data(), dst.data(), multiDst.size());
    const void* srcPtrs[2] = {preparedSrcA.data(), preparedSrcB.data()};
    const uint16_t coeffs[2] = {0x2201u, 0x3345u};
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiDst.data(), srcPtrs, multiDst.size(), coeffs, mutScratch);
  }

  auto direct = dst;
  auto jit = dst;
  gf16_xor_prepare_aarch64(direct.data(), dst.data(), direct.size());
  gf16_xor_prepare_aarch64(jit.data(), dst.data(), jit.size());
  gf16_xor_jit_muladd_aarch64(nullptr, direct.data(), preparedSrcA.data(), direct.size(), 0x1234u, nullptr);
  gf16_xor_jit_muladd_aarch64(nullptr, jit.data(), preparedSrcA.data(), jit.size(), 0x1234u, mutScratch);
  gf16_xor_jit_uninit_aarch64(mutScratch);

  return require(jit == direct, "single-region live JIT page should survive multi-path overwrite");
#else
  return true;
#endif
}

std::vector<uint16_t> load_words(const std::vector<uint8_t>& bytes) {
  std::vector<uint16_t> words(bytes.size() / sizeof(uint16_t));
  std::memcpy(words.data(), bytes.data(), bytes.size());
  return words;
}

bool test_muladd_multi_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto src0 = make_block();
  auto src1 = make_block();
  std::rotate(src1.begin(), src1.begin() + 17, src1.end());
  auto dst = make_block();
  std::reverse(dst.begin(), dst.end());

  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  auto dstWords = load_words(dst);

  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  auto preparedDst = dst;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
  gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());

  const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
  const uint16_t coeffs[2] = {0x100bu, 0x4455u};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, preparedDst.data(), srcPtrs, preparedDst.size(), coeffs, nullptr);
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = dstWords[i] ^ gf16_mul_ref(src0Words[i], coeffs[0]) ^ gf16_mul_ref(src1Words[i], coeffs[1]);
    if (!require(outWords[i] == expected, "_mul_add_multi mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_stridepf_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto src0 = make_block();
  auto src1 = make_block();
  std::rotate(src1.begin(), src1.begin() + 29, src1.end());
  auto dst = make_block();

  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  auto dstWords = load_words(dst);

  std::vector<uint8_t> preparedSrc(2 * kBlockBytes);
  auto preparedDst = dst;
  gf16_xor_prepare_aarch64(preparedSrc.data(), src0.data(), kBlockBytes);
  gf16_xor_prepare_aarch64(preparedSrc.data() + kBlockBytes, src1.data(), kBlockBytes);
  gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());

  const uint16_t coeffs[2] = {0x31u, 0x2201u};
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, kBlockBytes, preparedDst.data(), preparedSrc.data(), preparedDst.size(), coeffs, nullptr, nullptr);
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = dstWords[i] ^ gf16_mul_ref(src0Words[i], coeffs[0]) ^ gf16_mul_ref(src1Words[i], coeffs[1]);
    if (!require(outWords[i] == expected, "_mul_add_multi_stridepf mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_packed_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto src0 = make_block();
  auto src1 = make_block();
  auto dst = make_block();

  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  auto dstWords = load_words(dst);

  std::vector<uint8_t> preparedPacked(2 * kBlockBytes);
  auto preparedDst = dst;
  gf16_xor_prepare_aarch64(preparedPacked.data(), src0.data(), kBlockBytes);
  gf16_xor_prepare_aarch64(preparedPacked.data() + kBlockBytes, src1.data(), kBlockBytes);
  gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());

  const uint16_t coeffs[2] = {0x7u, 0x88a1u};
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, preparedDst.data(), preparedPacked.data(), preparedDst.size(), coeffs, nullptr);
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = dstWords[i] ^ gf16_mul_ref(src0Words[i], coeffs[0]) ^ gf16_mul_ref(src1Words[i], coeffs[1]);
    if (!require(outWords[i] == expected, "_mul_add_multi_packed mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_packpf_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto src0 = make_block();
  auto src1 = make_block();
  auto dst = make_block();

  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  auto dstWords = load_words(dst);

  std::vector<uint8_t> preparedPacked(2 * kBlockBytes);
  auto preparedDst = dst;
  gf16_xor_prepare_aarch64(preparedPacked.data(), src0.data(), kBlockBytes);
  gf16_xor_prepare_aarch64(preparedPacked.data() + kBlockBytes, src1.data(), kBlockBytes);
  gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());

  const uint16_t coeffs[2] = {0x1fu, 0x4003u};
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, preparedDst.data(), preparedPacked.data(), preparedDst.size(), coeffs, nullptr, nullptr, nullptr);
  gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = dstWords[i] ^ gf16_mul_ref(src0Words[i], coeffs[0]) ^ gf16_mul_ref(src1Words[i], coeffs[1]);
    if (!require(outWords[i] == expected, "_mul_add_multi_packpf mismatch against scalar GF16 reference")) {
      return false;
    }
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_coefficient_one_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto src0 = make_bytes(3 * kBlockBytes);
  auto src1 = make_bytes(3 * kBlockBytes);
  auto dst = make_bytes(3 * kBlockBytes);
  std::rotate(src0.begin(), src0.begin() + 9, src0.end());
  std::rotate(src1.begin(), src1.begin() + 21, src1.end());

  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  auto dstWords = load_words(dst);

  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "coefficient-one multi mutScratch should allocate")) return false;

  {
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());
    const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
    const uint16_t coeffs[2] = {1u, 0x2201u};
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, preparedDst.data(), srcPtrs, preparedDst.size(), coeffs, mutScratch);
    gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());
    auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
    for (size_t i = 0; i < kWords * 3; i++) {
      uint16_t expected = dstWords[i] ^ src0Words[i] ^ gf16_mul_ref(src1Words[i], coeffs[1]);
      if (!require(outWords[i] == expected, "_mul_add_multi coefficient 1 should reduce to XOR for that source")) {
        gf16_xor_jit_uninit_aarch64(mutScratch);
        return false;
      }
    }
  }

  {
    std::vector<uint8_t> preparedStride(2 * src0.size());
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedStride.data(), src0.data(), src0.size());
    gf16_xor_prepare_aarch64(preparedStride.data() + src0.size(), src1.data(), src1.size());
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());
    const uint16_t coeffs[2] = {1u, 0x2201u};
    gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, src0.size(), preparedDst.data(), preparedStride.data(), preparedDst.size(), coeffs, mutScratch, preparedStride.data());
    gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());
    auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
    for (size_t i = 0; i < kWords * 3; i++) {
      uint16_t expected = dstWords[i] ^ src0Words[i] ^ gf16_mul_ref(src1Words[i], coeffs[1]);
      if (!require(outWords[i] == expected, "_mul_add_multi_stridepf coefficient 1 should reduce to XOR for that source")) {
        gf16_xor_jit_uninit_aarch64(mutScratch);
        return false;
      }
    }
  }

  {
    std::vector<uint8_t> packed(2 * src0.size());
    for (size_t block = 0; block < src0.size(); block += kBlockBytes) {
      size_t packedOffset = (block / kBlockBytes) * 2 * kBlockBytes;
      gf16_xor_prepare_aarch64(packed.data() + packedOffset, src0.data() + block, kBlockBytes);
      gf16_xor_prepare_aarch64(packed.data() + packedOffset + kBlockBytes, src1.data() + block, kBlockBytes);
    }
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());
    const uint16_t coeffs[2] = {1u, 0x2201u};
    gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, preparedDst.data(), packed.data(), preparedDst.size(), coeffs, mutScratch);
    gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());
    auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
    for (size_t i = 0; i < kWords * 3; i++) {
      uint16_t expected = dstWords[i] ^ src0Words[i] ^ gf16_mul_ref(src1Words[i], coeffs[1]);
      if (!require(outWords[i] == expected, "_mul_add_multi_packed coefficient 1 should reduce to XOR for that source")) {
        gf16_xor_jit_uninit_aarch64(mutScratch);
        return false;
      }
    }
  }

  {
    std::vector<uint8_t> packed(2 * src0.size());
    for (size_t block = 0; block < src0.size(); block += kBlockBytes) {
      size_t packedOffset = (block / kBlockBytes) * 2 * kBlockBytes;
      gf16_xor_prepare_aarch64(packed.data() + packedOffset, src0.data() + block, kBlockBytes);
      gf16_xor_prepare_aarch64(packed.data() + packedOffset + kBlockBytes, src1.data() + block, kBlockBytes);
    }
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());
    const uint16_t coeffs[2] = {1u, 0x2201u};
    gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, preparedDst.data(), packed.data(), preparedDst.size(), coeffs, mutScratch, packed.data(), preparedDst.data());
    gf16_xor_finish_aarch64(preparedDst.data(), preparedDst.size());
    auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
    for (size_t i = 0; i < kWords * 3; i++) {
      uint16_t expected = dstWords[i] ^ src0Words[i] ^ gf16_mul_ref(src1Words[i], coeffs[1]);
      if (!require(outWords[i] == expected, "_mul_add_multi_packpf coefficient 1 should reduce to XOR for that source")) {
        gf16_xor_jit_uninit_aarch64(mutScratch);
        return false;
      }
    }
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_chunked_matches_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  constexpr unsigned kRegions = 10;
  auto dst = make_bytes(3 * kBlockBytes);
  auto dstWords = load_words(dst);

  std::vector<std::vector<uint8_t>> srcBytes(kRegions);
  std::vector<std::vector<uint8_t>> preparedSrc(kRegions);
  std::vector<std::vector<uint16_t>> srcWords(kRegions);
  std::vector<const void*> srcPtrs(kRegions);
  uint16_t coeffs[kRegions];

  for (unsigned region = 0; region < kRegions; region++) {
    srcBytes[region] = make_bytes(3 * kBlockBytes);
    std::rotate(srcBytes[region].begin(), srcBytes[region].begin() + (region * 13 + 5) % srcBytes[region].size(), srcBytes[region].end());
    preparedSrc[region] = srcBytes[region];
    srcWords[region] = load_words(srcBytes[region]);
    gf16_xor_prepare_aarch64(preparedSrc[region].data(), srcBytes[region].data(), preparedSrc[region].size());
    srcPtrs[region] = preparedSrc[region].data();
    coeffs[region] = static_cast<uint16_t>(0x1001u + region * 0x111u);
  }

  auto direct = dst;
  auto jit = dst;
  gf16_xor_prepare_aarch64(direct.data(), dst.data(), direct.size());
  gf16_xor_prepare_aarch64(jit.data(), dst.data(), jit.size());

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "chunked multi mutScratch should allocate")) return false;

  gf16_xor_jit_muladd_multi_aarch64(nullptr, kRegions, 0, direct.data(), srcPtrs.data(), direct.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, kRegions, 0, jit.data(), srcPtrs.data(), jit.size(), coeffs, mutScratch);
  gf16_xor_jit_uninit_aarch64(mutScratch);

  if (!require(jit == direct, "chunked multi JIT path should match direct execution")) return false;

  gf16_xor_finish_aarch64(jit.data(), jit.size());
  auto* outWords = reinterpret_cast<const uint16_t*>(jit.data());
  for (size_t i = 0; i < kWords * 3; i++) {
    uint16_t expected = dstWords[i];
    for (unsigned region = 0; region < kRegions; region++)
      expected ^= gf16_mul_ref(srcWords[region][i], coeffs[region]);
    if (!require(outWords[i] == expected, "chunked multi output mismatch against scalar GF16 reference")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_chunked_surface_variants_match_reference() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_runtime_available()) return true;
  constexpr unsigned kRegions = 10;
  auto dst = make_bytes(2 * kBlockBytes);
  std::vector<std::vector<uint8_t>> srcBytes(kRegions);
  std::vector<std::vector<uint8_t>> preparedSrc(kRegions);
  uint16_t coeffs[kRegions];

  for (unsigned region = 0; region < kRegions; region++) {
    srcBytes[region] = make_bytes(2 * kBlockBytes);
    std::rotate(srcBytes[region].begin(), srcBytes[region].begin() + (region * 7 + 3) % srcBytes[region].size(), srcBytes[region].end());
    preparedSrc[region] = srcBytes[region];
    gf16_xor_prepare_aarch64(preparedSrc[region].data(), srcBytes[region].data(), preparedSrc[region].size());
    coeffs[region] = static_cast<uint16_t>(0x123u + region * 0x211u);
  }

  std::vector<uint8_t> preparedStride(kRegions * dst.size());
  std::vector<uint8_t> preparedPacked(kRegions * dst.size());
  std::vector<const void*> srcPtrs(kRegions);
  for (unsigned region = 0; region < kRegions; region++) {
    std::memcpy(preparedStride.data() + region * dst.size(), preparedSrc[region].data(), dst.size());
    srcPtrs[region] = preparedSrc[region].data();
  }
  for (size_t block = 0; block < dst.size(); block += kBlockBytes) {
    size_t packedOffset = (block / kBlockBytes) * kRegions * kBlockBytes;
    for (unsigned region = 0; region < kRegions; region++)
      std::memcpy(preparedPacked.data() + packedOffset + region * kBlockBytes, preparedSrc[region].data() + block, kBlockBytes);
  }

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "chunked multi surface mutScratch should allocate")) return false;

  auto plainDirect = dst;
  auto strideJit = dst;
  auto packedJit = dst;
  auto packpfJit = dst;
  gf16_xor_prepare_aarch64(plainDirect.data(), dst.data(), plainDirect.size());
  gf16_xor_prepare_aarch64(strideJit.data(), dst.data(), strideJit.size());
  gf16_xor_prepare_aarch64(packedJit.data(), dst.data(), packedJit.size());
  gf16_xor_prepare_aarch64(packpfJit.data(), dst.data(), packpfJit.size());

  gf16_xor_jit_muladd_multi_aarch64(nullptr, kRegions, 0, plainDirect.data(), srcPtrs.data(), plainDirect.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, kRegions, dst.size(), strideJit.data(), preparedStride.data(), strideJit.size(), coeffs, mutScratch, preparedStride.data());
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, kRegions, kRegions, packedJit.data(), preparedPacked.data(), packedJit.size(), coeffs, mutScratch);
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, kRegions, kRegions, packpfJit.data(), preparedPacked.data(), packpfJit.size(), coeffs, mutScratch, preparedPacked.data(), packpfJit.data());
  gf16_xor_jit_uninit_aarch64(mutScratch);

  if (!require(strideJit == plainDirect, "chunked stridepf JIT path should match plain multi direct execution")) return false;
  if (!require(packedJit == plainDirect, "chunked packed JIT path should match plain multi direct execution")) return false;
  if (!require(packpfJit == plainDirect, "chunked packpf JIT path should match plain multi direct execution")) return false;
  return true;
#else
  return true;
#endif
}

bool test_multi_region_mutscratch_matches_direct_path() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_runtime_available()) return true;
  auto src0 = make_bytes(3 * kBlockBytes);
  auto src1 = make_bytes(3 * kBlockBytes);
  std::rotate(src1.begin(), src1.begin() + 31, src1.end());
  auto dst = make_bytes(3 * kBlockBytes);

  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());

  const uint16_t coeffs[2] = {0x100bu, 0x4455u};
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "multi-region mutScratch should allocate")) return false;

  auto multiDirect = dst;
  auto multiJit = dst;
  gf16_xor_prepare_aarch64(multiDirect.data(), dst.data(), multiDirect.size());
  gf16_xor_prepare_aarch64(multiJit.data(), dst.data(), multiJit.size());
  const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiDirect.data(), srcPtrs, multiDirect.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiJit.data(), srcPtrs, multiJit.size(), coeffs, mutScratch);
  if (!require(multiJit == multiDirect, "mutScratch multi path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  std::vector<uint8_t> preparedStride(2 * src0.size());
  gf16_xor_prepare_aarch64(preparedStride.data(), src0.data(), src0.size());
  gf16_xor_prepare_aarch64(preparedStride.data() + src0.size(), src1.data(), src1.size());
  auto strideDirect = dst;
  auto strideJit = dst;
  gf16_xor_prepare_aarch64(strideDirect.data(), dst.data(), strideDirect.size());
  gf16_xor_prepare_aarch64(strideJit.data(), dst.data(), strideJit.size());
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, src0.size(), strideDirect.data(), preparedStride.data(), strideDirect.size(), coeffs, nullptr, preparedStride.data());
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, src0.size(), strideJit.data(), preparedStride.data(), strideJit.size(), coeffs, mutScratch, preparedStride.data());
  if (!require(strideJit == strideDirect, "mutScratch stridepf path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  std::vector<uint8_t> packed(2 * src0.size());
  for (size_t block = 0; block < src0.size(); block += kBlockBytes) {
    size_t packedOffset = (block / kBlockBytes) * 2 * kBlockBytes;
    gf16_xor_prepare_aarch64(packed.data() + packedOffset, src0.data() + block, kBlockBytes);
    gf16_xor_prepare_aarch64(packed.data() + packedOffset + kBlockBytes, src1.data() + block, kBlockBytes);
  }
  auto packedDirect = dst;
  auto packedJit = dst;
  gf16_xor_prepare_aarch64(packedDirect.data(), dst.data(), packedDirect.size());
  gf16_xor_prepare_aarch64(packedJit.data(), dst.data(), packedJit.size());
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, packedDirect.data(), packed.data(), packedDirect.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, packedJit.data(), packed.data(), packedJit.size(), coeffs, mutScratch);
  if (!require(packedJit == packedDirect, "mutScratch packed path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  auto packpfDirect = dst;
  auto packpfJit = dst;
  gf16_xor_prepare_aarch64(packpfDirect.data(), dst.data(), packpfDirect.size());
  gf16_xor_prepare_aarch64(packpfJit.data(), dst.data(), packpfJit.size());
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, packpfDirect.data(), packed.data(), packpfDirect.size(), coeffs, nullptr, packed.data(), packpfDirect.data());
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, packpfJit.data(), packed.data(), packpfJit.size(), coeffs, mutScratch, packed.data(), packpfJit.data());
  if (!require(packpfJit == packpfDirect, "mutScratch packpf path should match direct fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_multi_region_jit_reuse_after_single() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_runtime_available()) return true;
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "multi-region JIT reuse mutScratch should allocate")) return false;

  const uint16_t coeffs[2] = {0x1234u, 0x2201u};
  {
    auto src0 = make_bytes(3 * kBlockBytes);
    auto src1 = make_bytes(3 * kBlockBytes);
    auto dst = make_bytes(3 * kBlockBytes);
    std::rotate(src0.begin(), src0.begin() + 11, src0.end());
    std::rotate(src1.begin(), src1.begin() + 17, src1.end());

    auto preparedSrc0 = src0;
    auto preparedSrc1 = src1;
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
    gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());
    const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, preparedDst.data(), srcPtrs, preparedDst.size(), coeffs, mutScratch);
  }

  {
    auto src = make_bytes(3 * kBlockBytes);
    auto dst = make_bytes(3 * kBlockBytes);
    auto preparedSrc = src;
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedSrc.data(), src.data(), preparedSrc.size());
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());
    gf16_xor_jit_muladd_aarch64(nullptr, preparedDst.data(), preparedSrc.data(), preparedDst.size(), 0x4455u, mutScratch);
  }

  auto src0 = make_bytes(3 * kBlockBytes);
  auto src1 = make_bytes(3 * kBlockBytes);
  auto dst = make_bytes(3 * kBlockBytes);
  std::rotate(src0.begin(), src0.begin() + 23, src0.end());
  std::rotate(src1.begin(), src1.begin() + 31, src1.end());

  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  auto direct = dst;
  auto jit = dst;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
  gf16_xor_prepare_aarch64(direct.data(), dst.data(), direct.size());
  gf16_xor_prepare_aarch64(jit.data(), dst.data(), jit.size());
  const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, direct.data(), srcPtrs, direct.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, jit.data(), srcPtrs, jit.size(), coeffs, mutScratch);
  gf16_xor_jit_uninit_aarch64(mutScratch);

  return require(jit == direct, "multi-region live JIT page should survive single-region overwrite");
#else
  return true;
#endif
}

bool test_galois16mul_aarch64_method() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  if (!aarch64_xor_jit_method_available()) return true;

  void* rawMutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(rawMutScratch != nullptr, "raw AArch64 XOR-JIT mutScratch allocation should succeed")) return false;
  gf16_xor_jit_uninit_aarch64(rawMutScratch);

  Galois16Mul gf(GF16_XOR_JIT_AARCH64);
  if (!require(gf.info().id == GF16_XOR_JIT_AARCH64, "explicit AArch64 XOR-JIT selection should stick")) return false;
  if (!require(gf.info().alignment == 16, "AArch64 XOR-JIT alignment should be 16")) return false;
  if (!require(gf.info().stride == kBlockBytes, "AArch64 XOR-JIT stride should be 256")) return false;
  if (!require(gf.info().cksumSize == 16, "AArch64 XOR-JIT checksum size should be 16")) return false;
  if (!require(gf.info().prefetchDownscale == 1, "AArch64 XOR-JIT prefetch downscale should be 1")) return false;
  if (!require(gf.info().idealInputMultiple == 1, "AArch64 XOR-JIT ideal input multiple should be 1")) return false;
  if (!require(gf.info().idealChunkSize == 64 * 1024, "AArch64 XOR-JIT ideal chunk size should be 64KiB")) return false;

  auto srcBytes = make_block();
  auto dstBytes = make_block();
  std::rotate(dstBytes.begin(), dstBytes.begin() + 41, dstBytes.end());

  auto srcWords = load_words(srcBytes);
  auto dstWords = load_words(dstBytes);

  auto preparedSrc = srcBytes;
  auto preparedDst = dstBytes;
  gf.prepare(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf.prepare(preparedDst.data(), dstBytes.data(), preparedDst.size());

  void* mutScratch = gf.mutScratch_alloc();
  if (!require(mutScratch != nullptr, "AArch64 XOR-JIT should allocate mutable scratch")) return false;
  gf.mul_add(preparedDst.data(), preparedSrc.data(), preparedDst.size(), 0x2345u, mutScratch);
  gf.mutScratch_free(mutScratch);
  gf.finish(preparedDst.data(), preparedDst.size());

  auto* outWords = reinterpret_cast<const uint16_t*>(preparedDst.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = static_cast<uint16_t>(dstWords[i] ^ gf16_mul_ref(srcWords[i], 0x2345u));
    if (!require(outWords[i] == expected, "Galois16Mul AArch64 XOR-JIT mul_add mismatch")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_galois16mul_aarch64_default_selection() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods selected = Galois16Mul::default_method(512 * 1024, 2, 1, false);
  if (!require(selected == GF16_XOR_JIT_AARCH64, "AArch64 XOR-JIT should be the default for large low-input create paths when runtime JIT setup succeeds")) return false;

  Galois16Methods invertSelected = Galois16Mul::default_method(512 * 1024, 2, 1, true);
  if (!require(invertSelected != GF16_XOR_JIT_AARCH64, "AArch64 XOR-JIT should not be the default for invert paths")) return false;

  Galois16Methods manyInputsSelected = Galois16Mul::default_method(512 * 1024, 4, 1, false);
  if (!require(manyInputsSelected != GF16_XOR_JIT_AARCH64, "AArch64 XOR-JIT should not be the default for higher input counts")) return false;

  Galois16Methods smallRegionSelected = Galois16Mul::default_method(64 * 1024, 2, 1, false);
  if (!require(smallRegionSelected != GF16_XOR_JIT_AARCH64, "AArch64 XOR-JIT should not be the default for small regions")) return false;
  return true;
#else
  return true;
#endif
}

bool test_aarch64_jit_unavailable_fallback() {
#if defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  int savedAvailable = gf16_xor_available_aarch64;
  gf16_xor_available_aarch64 = 0;

  auto methods = Galois16Mul::availableMethods(false);
  bool listed = std::find(methods.begin(), methods.end(), GF16_XOR_JIT_AARCH64) != methods.end();
  bool defaulted = Galois16Mul::default_method(512 * 1024, 2, 1, false) == GF16_XOR_JIT_AARCH64;
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();

  bool ok = require(!listed, "AArch64 XOR-JIT should not be listed when JIT setup is unavailable") &&
            require(!defaulted, "AArch64 XOR-JIT should not be defaulted when JIT setup is unavailable") &&
            require(mutScratch != nullptr, "AArch64 mutScratch without a JIT page should still allocate for direct fallback");

  if (ok) {
    auto src0Bytes = make_bytes(kBlockBytes * 2);
    auto src1Bytes = make_bytes(kBlockBytes * 2);
    std::rotate(src1Bytes.begin(), src1Bytes.begin() + 19, src1Bytes.end());
    auto singleDirect = make_bytes(kBlockBytes * 2);
    auto singleFallback = singleDirect;
    auto multiDirect = singleDirect;
    auto multiFallback = singleDirect;
    auto preparedSrc0 = src0Bytes;
    auto preparedSrc1 = src1Bytes;
    gf16_xor_prepare_aarch64(preparedSrc0.data(), src0Bytes.data(), preparedSrc0.size());
    gf16_xor_prepare_aarch64(preparedSrc1.data(), src1Bytes.data(), preparedSrc1.size());
    gf16_xor_prepare_aarch64(singleDirect.data(), singleDirect.data(), singleDirect.size());
    gf16_xor_prepare_aarch64(singleFallback.data(), singleFallback.data(), singleFallback.size());
    gf16_xor_prepare_aarch64(multiDirect.data(), multiDirect.data(), multiDirect.size());
    gf16_xor_prepare_aarch64(multiFallback.data(), multiFallback.data(), multiFallback.size());

    gf16_xor_jit_muladd_aarch64(nullptr, singleDirect.data(), preparedSrc0.data(), singleDirect.size(), 0x2201u, nullptr);
    gf16_xor_jit_muladd_aarch64(nullptr, singleFallback.data(), preparedSrc0.data(), singleFallback.size(), 0x2201u, mutScratch);
    ok = require(singleFallback == singleDirect, "AArch64 mutScratch without a JIT page should use direct single-region fallback execution");

    const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
    const uint16_t coeffs[2] = {0x2201u, 0x100bu};
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiDirect.data(), srcPtrs, multiDirect.size(), coeffs, nullptr);
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiFallback.data(), srcPtrs, multiFallback.size(), coeffs, mutScratch);
    ok = ok && require(multiFallback == multiDirect, "AArch64 mutScratch without a JIT page should use direct multi-region fallback execution");
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  gf16_xor_available_aarch64 = savedAvailable;
  return ok;
#else
  return true;
#endif
}

bool test_aarch64_transform_xor_layout() {
#if defined(__aarch64__)
  std::vector<uint16_t> words(kWords, 0);
  std::vector<uint8_t> prepared(kBlockBytes, 0);

  words[0] = 0x8000u;
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[0] == 0x01u && prepared[1] == 0x00u, "word 0 bit 15 should map to lane 0 group 0 mask bit 0")) return false;

  std::fill(words.begin(), words.end(), 0);
  words[15] = 0x8000u;
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[0] == 0x00u && prepared[1] == 0x80u, "word 15 bit 15 should map to lane 0 group 0 mask bit 15")) return false;

  std::fill(words.begin(), words.end(), 0);
  words[16] = 0x8000u;
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[2] == 0x01u && prepared[3] == 0x00u, "word 16 bit 15 should map to lane 0 group 1 mask bit 0")) return false;

  std::fill(words.begin(), words.end(), 0);
  words[0] = 0x0080u;
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[8*16] == 0x01u && prepared[8*16 + 1] == 0x00u, "word 0 bit 7 should map to lane 8 group 0 mask bit 0")) return false;

  std::fill(words.begin(), words.end(), 0);
  words[0] = 0x0001u;
  gf16_xor_prepare_aarch64(prepared.data(), words.data(), prepared.size());
  if (!require(prepared[15*16] == 0x01u && prepared[15*16 + 1] == 0x00u, "word 0 bit 0 should map to lane 15 group 0 mask bit 0")) return false;

  return true;
#else
  return true;
#endif
}

bool test_galois16mul_aarch64_partial_packsum() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Mul gf(GF16_XOR_JIT_AARCH64);

  constexpr size_t kSliceLen = kBlockBytes * 2;
  constexpr size_t kChunkLen = kBlockBytes * 3;
  auto src = make_bytes(kSliceLen);
  std::vector<uint8_t> packed(kChunkLen);
  std::vector<uint8_t> partialPacked(kChunkLen);

  gf.prepare_packed_cksum(packed.data(), src.data(), src.size(), kSliceLen, 1, 0, kChunkLen);
  gf.prepare_partial_packsum(partialPacked.data(), src.data(), src.size(), kSliceLen, 1, 0, kChunkLen, 0, kBlockBytes);
  gf.prepare_partial_packsum(partialPacked.data(), src.data() + kBlockBytes, src.size(), kSliceLen, 1, 0, kChunkLen, kBlockBytes, kBlockBytes);
  if (partialPacked != packed) {
    size_t diff = 0;
    while (diff < packed.size() && partialPacked[diff] == packed[diff]) diff++;
    std::cerr << "partial packsum diff at " << diff << ": "
              << static_cast<unsigned>(partialPacked[diff]) << " vs "
              << static_cast<unsigned>(packed[diff]) << std::endl;
    return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_controller_cpu_aarch64_xorjit_roundtrip() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  auto src = make_block();
  auto srcWords = load_words(src);
  std::vector<uint8_t> out(kBlockBytes, 0);
  const uint16_t coeffs[1] = {0x2345u};

  PAR2ProcCPU proc(2);
  proc.setSliceSize(kBlockBytes);
  if (!require(proc.init(GF16_XOR_JIT_AARCH64, 1, 0), "PAR2ProcCPU init should succeed for AArch64 XOR-JIT")) return false;
  proc.setNumThreads(1);
  if (!require(proc.setCurrentSliceSize(kBlockBytes), "PAR2ProcCPU should accept the test slice size")) return false;
  if (!require(proc.setRecoverySlices(1), "PAR2ProcCPU should allocate one recovery slice")) return false;

  auto addFuture = proc.addInput(src.data(), src.size(), coeffs, true);
  addFuture.get();
  auto endFuture = proc.endInput();
  endFuture.get();

  auto outFuture = proc.getOutput(0, out.data());
  bool valid = outFuture.get();

  auto* outWords = reinterpret_cast<const uint16_t*>(out.data());
  bool dataOk = true;
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = gf16_mul_ref(srcWords[i], coeffs[0]);
    if (outWords[i] != expected) dataOk = false;
  }
  if (!require(dataOk, "controller round-trip output mismatch")) return false;
  if (!require(valid, "controller output checksum should validate")) return false;
  return true;
#else
  return true;
#endif
}

bool test_controller_cpu_auto_aarch64_selection() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  PAR2ProcCPU largeProc(2);
  largeProc.setSliceSize(512 * 1024);
  if (!require(largeProc.init(GF16_AUTO, 2), "PAR2ProcCPU auto init should succeed")) return false;
  if (!require(std::string(largeProc.getMethodName()) == Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64),
               "PAR2ProcCPU auto init should pick AArch64 XOR-JIT for large low-input create paths when runtime JIT setup succeeds")) return false;

  PAR2ProcCPU manyInputsProc(2);
  manyInputsProc.setSliceSize(512 * 1024);
  if (!require(manyInputsProc.init(GF16_AUTO, 4), "PAR2ProcCPU auto init should succeed for higher input grouping")) return false;
  if (!require(std::string(manyInputsProc.getMethodName()) != Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64),
               "PAR2ProcCPU auto init should not pick AArch64 XOR-JIT for higher input grouping")) return false;

  PAR2ProcCPU smallProc(2);
  smallProc.setSliceSize(64 * 1024);
  if (!require(smallProc.init(GF16_AUTO, 2), "PAR2ProcCPU auto init should succeed for small slices")) return false;
  if (!require(std::string(smallProc.getMethodName()) != Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64),
               "PAR2ProcCPU auto init should not pick AArch64 XOR-JIT for small slices")) return false;
  return true;
#else
  return true;
#endif
}

bool test_controller_cpu_xorjit_matches_clmul_for_first_batch() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods controlMethod = aarch64_clmul_control_method();
  if (controlMethod == GF16_AUTO) return true;

  auto src0 = make_block();
  auto src1 = make_block();
  std::rotate(src1.begin(), src1.begin() + 37, src1.end());
  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  std::vector<uint8_t> xorjitOut(kBlockBytes, 0);
  std::vector<uint8_t> controlOut(kBlockBytes, 0);
  const uint16_t coeffs[1] = {1u};

  auto run = [&](Galois16Methods method, std::vector<uint8_t>& out) -> bool {
    PAR2ProcCPU proc(2);
    proc.setSliceSize(kBlockBytes);
    if (!require(proc.init(method, 2, 0), "controller differential test init should succeed")) return false;
    proc.setNumThreads(1);
    if (!require(proc.setCurrentSliceSize(kBlockBytes), "controller differential test should accept slice size")) return false;
    if (!require(proc.setRecoverySlices(1), "controller differential test should allocate one recovery slice")) return false;
    auto add0 = proc.addInput(src0.data(), src0.size(), coeffs, false);
    add0.get();
    auto add1 = proc.addInput(src1.data(), src1.size(), coeffs, true);
    add1.get();
    auto endFuture = proc.endInput();
    endFuture.get();
    auto outFuture = proc.getOutput(0, out.data());
    return outFuture.get();
  };

  bool xorjitValid = run(GF16_XOR_JIT_AARCH64, xorjitOut);
  bool controlValid = run(controlMethod, controlOut);
  if (!(xorjitValid && controlValid)) {
    size_t diff = 0;
    while (diff < xorjitOut.size() && xorjitOut[diff] == controlOut[diff]) diff++;
    std::cerr << "controller differential valid flags: xorjit=" << xorjitValid
              << " control=" << controlValid
              << " data_equal=" << (xorjitOut == controlOut)
              << " first_diff=" << diff << std::endl;
    return false;
  }
  if (!require(xorjitOut == controlOut, "Xor-Jit controller first batch should match CLMul control")) return false;

  auto* outWords = reinterpret_cast<const uint16_t*>(xorjitOut.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = static_cast<uint16_t>(src0Words[i] ^ src1Words[i]);
    if (!require(outWords[i] == expected, "controller first batch identity output should equal source XOR")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_controller_cpu_xorjit_matches_clmul_for_multi_output_batch() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods controlMethod = aarch64_clmul_control_method();
  if (controlMethod == GF16_AUTO) return true;

  constexpr size_t kControllerSliceBytes = 256 * 1024;
  const uint16_t exponents[2] = {0u, 1u};
  std::vector<uint8_t> src0(kControllerSliceBytes);
  std::vector<uint8_t> src1(kControllerSliceBytes);
  for (size_t i = 0; i < src0.size(); i++) {
    src0[i] = static_cast<uint8_t>((i * 17 + 3) & 0xff);
    src1[i] = static_cast<uint8_t>((i * 29 + 11) & 0xff);
  }

  auto run = [&](Galois16Methods method, std::array<std::vector<uint8_t>, 2>& out, std::array<bool, 2>& valid) -> bool {
    PAR2ProcCPU proc(2);
    proc.setSliceSize(kControllerSliceBytes);
    if (!require(proc.init(method, 2, 0), "multi-output controller differential init should succeed")) return false;
    proc.setNumThreads(1);
    if (!require(proc.setCurrentSliceSize(kControllerSliceBytes), "multi-output controller differential should accept slice size")) return false;
    if (!require(proc.setRecoverySlices(2, exponents), "multi-output controller differential should allocate two recovery slices")) return false;
    auto add0 = proc.addInput(src0.data(), src0.size(), static_cast<uint16_t>(0), false);
    add0.get();
    auto add1 = proc.addInput(src1.data(), src1.size(), static_cast<uint16_t>(1), true);
    add1.get();
    auto endFuture = proc.endInput();
    endFuture.get();
    auto outFuture0 = proc.getOutput(0, out[0].data());
    auto outFuture1 = proc.getOutput(1, out[1].data());
    valid[0] = outFuture0.get();
    valid[1] = outFuture1.get();
    return true;
  };

  std::array<std::vector<uint8_t>, 2> xorjitOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<std::vector<uint8_t>, 2> controlOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<bool, 2> xorjitValid = {false, false};
  std::array<bool, 2> controlValid = {false, false};

  if (!run(GF16_XOR_JIT_AARCH64, xorjitOut, xorjitValid)) return false;
  if (!run(controlMethod, controlOut, controlValid)) return false;

  for (unsigned output = 0; output < 2; output++) {
    if (!(xorjitValid[output] && controlValid[output])) {
      size_t diff = 0;
      while (diff < xorjitOut[output].size() && xorjitOut[output][diff] == controlOut[output][diff]) diff++;
      std::cerr << "multi-output controller differential output=" << output
                << " xorjit=" << xorjitValid[output]
                << " control=" << controlValid[output]
                << " data_equal=" << (xorjitOut[output] == controlOut[output])
                << " first_diff=" << diff << std::endl;
      return false;
    }
    if (!require(xorjitOut[output] == controlOut[output], "Xor-Jit multi-output controller batch should match CLMul control")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_controller_cpu_xorjit_matches_clmul_for_multi_output_batch_threaded() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods controlMethod = aarch64_clmul_control_method();
  if (controlMethod == GF16_AUTO) return true;

  constexpr size_t kControllerSliceBytes = 256 * 1024;
  const uint16_t exponents[2] = {0u, 1u};
  std::vector<uint8_t> src0(kControllerSliceBytes);
  std::vector<uint8_t> src1(kControllerSliceBytes);
  for (size_t i = 0; i < src0.size(); i++) {
    src0[i] = static_cast<uint8_t>((i * 17 + 3) & 0xff);
    src1[i] = static_cast<uint8_t>((i * 29 + 11) & 0xff);
  }

  auto run = [&](Galois16Methods method, std::array<std::vector<uint8_t>, 2>& out, std::array<bool, 2>& valid) -> bool {
    PAR2ProcCPU proc(2);
    proc.setSliceSize(kControllerSliceBytes);
    if (!require(proc.init(method, 2, 0), "threaded multi-output controller differential init should succeed")) return false;
    proc.setNumThreads(4);
    if (!require(proc.setCurrentSliceSize(kControllerSliceBytes), "threaded multi-output controller differential should accept slice size")) return false;
    if (!require(proc.setRecoverySlices(2, exponents), "threaded multi-output controller differential should allocate two recovery slices")) return false;
    auto add0 = proc.addInput(src0.data(), src0.size(), static_cast<uint16_t>(0), false);
    add0.get();
    auto add1 = proc.addInput(src1.data(), src1.size(), static_cast<uint16_t>(1), true);
    add1.get();
    auto endFuture = proc.endInput();
    endFuture.get();
    auto outFuture0 = proc.getOutput(0, out[0].data());
    auto outFuture1 = proc.getOutput(1, out[1].data());
    valid[0] = outFuture0.get();
    valid[1] = outFuture1.get();
    return true;
  };

  std::array<std::vector<uint8_t>, 2> xorjitOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<std::vector<uint8_t>, 2> controlOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<bool, 2> xorjitValid = {false, false};
  std::array<bool, 2> controlValid = {false, false};

  if (!run(GF16_XOR_JIT_AARCH64, xorjitOut, xorjitValid)) return false;
  if (!run(controlMethod, controlOut, controlValid)) return false;

  for (unsigned output = 0; output < 2; output++) {
    if (!(xorjitValid[output] && controlValid[output])) {
      size_t diff = 0;
      while (diff < xorjitOut[output].size() && xorjitOut[output][diff] == controlOut[output][diff]) diff++;
      std::cerr << "threaded multi-output controller differential output=" << output
                << " xorjit=" << xorjitValid[output]
                << " control=" << controlValid[output]
                << " data_equal=" << (xorjitOut[output] == controlOut[output])
                << " first_diff=" << diff << std::endl;
      return false;
    }
    if (!require(xorjitOut[output] == controlOut[output], "Threaded Xor-Jit multi-output controller batch should match CLMul control")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_controller_cpu_xorjit_matches_clmul_for_creator_style_batches() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods controlMethod = aarch64_clmul_control_method();
  if (controlMethod == GF16_AUTO) return true;

  constexpr size_t kControllerSliceBytes = 256 * 1024;
  const uint16_t exponents[2] = {0u, 1u};
  std::vector<uint8_t> src0(kControllerSliceBytes);
  std::vector<uint8_t> src1(kControllerSliceBytes);
  for (size_t i = 0; i < src0.size(); i++) {
    src0[i] = static_cast<uint8_t>((i * 17 + 3) & 0xff);
    src1[i] = static_cast<uint8_t>((i * 29 + 11) & 0xff);
  }

  auto run = [&](Galois16Methods method, std::array<std::vector<uint8_t>, 2>& out, std::array<bool, 2>& valid) -> bool {
    PAR2ProcCPU proc(2);
    proc.setSliceSize(kControllerSliceBytes);
    if (!require(proc.init(method, 1, 0), "creator-style controller differential init should succeed")) return false;
    if (!require(proc.setCurrentSliceSize(kControllerSliceBytes), "creator-style controller differential should accept slice size")) return false;
    if (!require(proc.setRecoverySlices(2, exponents), "creator-style controller differential should allocate two recovery slices")) return false;
    auto add0 = proc.addInput(src0.data(), src0.size(), static_cast<uint16_t>(0), false);
    add0.get();
    auto add1 = proc.addInput(src1.data(), src1.size(), static_cast<uint16_t>(1), false);
    add1.get();
    auto endFuture = proc.endInput();
    endFuture.get();
    auto outFuture0 = proc.getOutput(0, out[0].data());
    auto outFuture1 = proc.getOutput(1, out[1].data());
    valid[0] = outFuture0.get();
    valid[1] = outFuture1.get();
    return true;
  };

  std::array<std::vector<uint8_t>, 2> xorjitOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<std::vector<uint8_t>, 2> controlOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<bool, 2> xorjitValid = {false, false};
  std::array<bool, 2> controlValid = {false, false};

  if (!run(GF16_XOR_JIT_AARCH64, xorjitOut, xorjitValid)) return false;
  if (!run(controlMethod, controlOut, controlValid)) return false;

  for (unsigned output = 0; output < 2; output++) {
    if (!(xorjitValid[output] && controlValid[output])) {
      size_t diff = 0;
      while (diff < xorjitOut[output].size() && xorjitOut[output][diff] == controlOut[output][diff]) diff++;
      std::cerr << "creator-style controller differential output=" << output
                << " xorjit=" << xorjitValid[output]
                << " control=" << controlValid[output]
                << " data_equal=" << (xorjitOut[output] == controlOut[output])
                << " first_diff=" << diff << std::endl;
      return false;
    }
    if (!require(xorjitOut[output] == controlOut[output], "Creator-style Xor-Jit controller batches should match CLMul control")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_par2proc_xorjit_matches_clmul_for_creator_style_batches() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods controlMethod = aarch64_clmul_control_method();
  if (controlMethod == GF16_AUTO) return true;

  constexpr size_t kControllerSliceBytes = 256 * 1024;
  const uint16_t exponents[2] = {0u, 1u};
  std::vector<uint8_t> src0(kControllerSliceBytes);
  std::vector<uint8_t> src1(kControllerSliceBytes);
  for (size_t i = 0; i < src0.size(); i++) {
    src0[i] = static_cast<uint8_t>((i * 17 + 3) & 0xff);
    src1[i] = static_cast<uint8_t>((i * 29 + 11) & 0xff);
  }

  auto run = [&](Galois16Methods method, std::array<std::vector<uint8_t>, 2>& out, std::array<bool, 2>& valid) -> bool {
    PAR2ProcCPU cpu(2);
    PAR2Proc parpar;
    if (!require(parpar.init(kControllerSliceBytes, {{&cpu, 0, kControllerSliceBytes}}), "creator-style PAR2Proc init should succeed")) return false;
    if (!require(cpu.init(method, 1, 0), "creator-style PAR2Proc CPU init should succeed")) return false;
    if (!require(parpar.setRecoverySlices(2, exponents), "creator-style PAR2Proc should allocate two recovery slices")) return false;
    parpar.discardOutput();
    auto add0 = parpar.addInput(src0.data(), src0.size(), static_cast<uint16_t>(0), false);
    add0.get();
    auto add1 = parpar.addInput(src1.data(), src1.size(), static_cast<uint16_t>(1), false);
    add1.get();
    auto endFuture = parpar.endInput();
    endFuture.get();
    auto outFuture0 = parpar.getOutput(0, out[0].data());
    auto outFuture1 = parpar.getOutput(1, out[1].data());
    valid[0] = outFuture0.get();
    valid[1] = outFuture1.get();
    return true;
  };

  std::array<std::vector<uint8_t>, 2> xorjitOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<std::vector<uint8_t>, 2> controlOut = {
      std::vector<uint8_t>(kControllerSliceBytes, 0),
      std::vector<uint8_t>(kControllerSliceBytes, 0),
  };
  std::array<bool, 2> xorjitValid = {false, false};
  std::array<bool, 2> controlValid = {false, false};

  if (!run(GF16_XOR_JIT_AARCH64, xorjitOut, xorjitValid)) return false;
  if (!run(controlMethod, controlOut, controlValid)) return false;

  for (unsigned output = 0; output < 2; output++) {
    if (!(xorjitValid[output] && controlValid[output])) {
      size_t diff = 0;
      while (diff < xorjitOut[output].size() && xorjitOut[output][diff] == controlOut[output][diff]) diff++;
      std::cerr << "creator-style PAR2Proc differential output=" << output
                << " xorjit=" << xorjitValid[output]
                << " control=" << controlValid[output]
                << " data_equal=" << (xorjitOut[output] == controlOut[output])
                << " first_diff=" << diff << std::endl;
      return false;
    }
    if (!require(xorjitOut[output] == controlOut[output], "Creator-style PAR2Proc Xor-Jit batches should match CLMul control")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_direct_packed_aarch64_xorjit_roundtrip() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  auto src = make_block();
  auto srcWords = load_words(src);
  std::vector<uint8_t> packed(kBlockBytes * 2, 0);
  std::vector<uint8_t> processed(kBlockBytes * 2, 0);
  std::vector<uint8_t> out(kBlockBytes, 0);
  std::vector<uint8_t> manualOut(kBlockBytes, 0);
  std::vector<uint8_t> prepared(kBlockBytes, 0);
  std::vector<uint8_t> singleMul(kBlockBytes, 0);

  Galois16Mul gf(GF16_XOR_JIT_AARCH64);
  const uint16_t coeffs[1] = {0x2345u};
  void* mutScratch = gf.mutScratch_alloc();
  if (!require(mutScratch != nullptr, "direct packed test should allocate mutable scratch")) return false;

  gf.prepare(prepared.data(), src.data(), src.size());
  gf.prepare_packed_cksum(packed.data(), src.data(), src.size(), kBlockBytes, 1, 0, kBlockBytes * 2);
  if (std::memcmp(prepared.data(), packed.data(), kBlockBytes) != 0) {
    size_t diff = 0;
    while (diff < kBlockBytes && prepared[diff] == packed[diff]) diff++;
    std::cerr << "packed checksum first block diff at " << diff << ": "
              << static_cast<unsigned>(prepared[diff]) << " vs "
              << static_cast<unsigned>(packed[diff]) << std::endl;
    return false;
  }
  gf.mul_add_multi_packed(1, 1, processed.data(), packed.data(), processed.size(), coeffs, mutScratch);
  gf.mul(singleMul.data(), prepared.data(), singleMul.size(), coeffs[0], mutScratch);
  if (!require(std::memcmp(singleMul.data(), processed.data(), kBlockBytes) == 0,
               "packed compute first block should match single-region mul")) return false;
  std::memcpy(manualOut.data(), processed.data(), kBlockBytes);
  gf.finish(manualOut.data(), manualOut.size());
  int valid = gf.finish_packed_cksum(out.data(), processed.data(), kBlockBytes, 1, 0, kBlockBytes * 2);
  gf.mutScratch_free(mutScratch);

  bool dataOk = true;
  auto* outWords = reinterpret_cast<const uint16_t*>(out.data());
  auto* manualWords = reinterpret_cast<const uint16_t*>(manualOut.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = gf16_mul_ref(srcWords[i], coeffs[0]);
    if (outWords[i] != expected) dataOk = false;
    if (!require(manualWords[i] == expected, "manual finish of packed data block mismatch")) return false;
  }
  if (!require(dataOk, "direct packed round-trip output mismatch")) return false;
  if (!require(valid == 1, "direct packed checksum should validate")) return false;
  return true;
#else
  return true;
#endif
}

bool test_prepare_packed_cksum_aarch64_interleaves_inputs() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;

  auto src0 = make_block();
  auto src1 = make_block();
  std::rotate(src1.begin(), src1.begin() + 37, src1.end());

  Galois16Mul gf(GF16_XOR_JIT_AARCH64);
  std::vector<uint8_t> packed(4 * kBlockBytes, 0);
  std::vector<uint8_t> single0(2 * kBlockBytes, 0);
  std::vector<uint8_t> single1(2 * kBlockBytes, 0);
  std::vector<uint8_t> expected(4 * kBlockBytes, 0);
  std::vector<uint8_t> processed(2 * kBlockBytes, 0);
  std::vector<uint8_t> expectedProcessed(2 * kBlockBytes, 0);
  const uint16_t coeffs[2] = {1u, 1u};
  void* mutScratch = gf.mutScratch_alloc();
  if (!require(mutScratch != nullptr, "packed checksum interleave test should allocate mutable scratch")) return false;

  gf.prepare_packed_cksum(packed.data(), src0.data(), src0.size(), kBlockBytes, 2, 0, 2 * kBlockBytes);
  gf.prepare_packed_cksum(packed.data(), src1.data(), src1.size(), kBlockBytes, 2, 1, 2 * kBlockBytes);
  gf.prepare_packed_cksum(single0.data(), src0.data(), src0.size(), kBlockBytes, 1, 0, 2 * kBlockBytes);
  gf.prepare_packed_cksum(single1.data(), src1.data(), src1.size(), kBlockBytes, 1, 0, 2 * kBlockBytes);

  std::memcpy(expected.data(), single0.data(), kBlockBytes);
  std::memcpy(expected.data() + kBlockBytes, single1.data(), kBlockBytes);
  std::memcpy(expected.data() + 2 * kBlockBytes, single0.data() + kBlockBytes, kBlockBytes);
  std::memcpy(expected.data() + 3 * kBlockBytes, single1.data() + kBlockBytes, kBlockBytes);

  if (!require(packed == expected, "packed checksum prepare should interleave input data and checksum blocks")) {
    gf.mutScratch_free(mutScratch);
    return false;
  }

  for (size_t i = 0; i < expectedProcessed.size(); i++)
    expectedProcessed[i] = static_cast<uint8_t>(single0[i] ^ single1[i]);

  gf.mul_add_multi_packed_first(2, 2, processed.data(), packed.data(), processed.size(), coeffs, mutScratch);
  gf.mutScratch_free(mutScratch);
  bool dataOk = std::memcmp(processed.data(), expectedProcessed.data(), kBlockBytes) == 0;
  bool checksumOk = std::memcmp(processed.data() + kBlockBytes, expectedProcessed.data() + kBlockBytes, kBlockBytes) == 0;
  if (!(dataOk && checksumOk)) {
    size_t dataDiff = 0;
    while (dataDiff < kBlockBytes && processed[dataDiff] == expectedProcessed[dataDiff]) dataDiff++;
    size_t checksumDiff = 0;
    while (checksumDiff < kBlockBytes &&
           processed[kBlockBytes + checksumDiff] == expectedProcessed[kBlockBytes + checksumDiff]) checksumDiff++;
    std::cerr << "packed checksum mul_add diff: data_ok=" << dataOk
              << " checksum_ok=" << checksumOk
              << " data_first_diff=" << dataDiff
              << " checksum_first_diff=" << checksumDiff << std::endl;
    return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_packed_cksum_first_op_xorjit_vs_clmul() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  Galois16Methods controlMethod = aarch64_clmul_control_method();
  if (controlMethod == GF16_AUTO) return true;

  auto src0 = make_block();
  auto src1 = make_block();
  std::rotate(src1.begin(), src1.begin() + 37, src1.end());
  auto src0Words = load_words(src0);
  auto src1Words = load_words(src1);
  const uint16_t coeffs[2] = {1u, 1u};

  auto run = [&](Galois16Methods method, std::vector<uint8_t>& out, bool& valid) {
    Galois16Mul gf(method);
    void* mutScratch = gf.mutScratch_alloc();
    if (method == GF16_XOR_JIT_AARCH64 &&
        !require(mutScratch != nullptr, "packed cksum differential should allocate XOR-JIT mutable scratch")) return false;

    std::vector<uint8_t> packed(4 * kBlockBytes, 0);
    std::vector<uint8_t> processed(2 * kBlockBytes, 0);
    gf.prepare_packed_cksum(packed.data(), src0.data(), src0.size(), kBlockBytes, 2, 0, 2 * kBlockBytes);
    gf.prepare_packed_cksum(packed.data(), src1.data(), src1.size(), kBlockBytes, 2, 1, 2 * kBlockBytes);
    gf.mul_add_multi_packed_first(2, 2, processed.data(), packed.data(), processed.size(), coeffs, mutScratch);
    valid = gf.finish_packed_cksum(out.data(), processed.data(), kBlockBytes, 1, 0, 2 * kBlockBytes) == 1;
    gf.mutScratch_free(mutScratch);
    return true;
  };

  std::vector<uint8_t> xorjitOut(kBlockBytes, 0);
  std::vector<uint8_t> controlOut(kBlockBytes, 0);
  bool xorjitValid = false;
  bool controlValid = false;
  if (!run(GF16_XOR_JIT_AARCH64, xorjitOut, xorjitValid)) return false;
  if (!run(controlMethod, controlOut, controlValid)) return false;

  if (!(xorjitValid && controlValid)) {
    size_t diff = 0;
    while (diff < xorjitOut.size() && xorjitOut[diff] == controlOut[diff]) diff++;
    std::cerr << "packed cksum differential valid flags: xorjit=" << xorjitValid
              << " control=" << controlValid
              << " data_equal=" << (xorjitOut == controlOut)
              << " first_diff=" << diff << std::endl;
    return false;
  }
  if (!require(xorjitOut == controlOut, "Xor-Jit packed first-op should match CLMul control")) return false;

  auto* outWords = reinterpret_cast<const uint16_t*>(xorjitOut.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expected = static_cast<uint16_t>(src0Words[i] ^ src1Words[i]);
    if (!require(outWords[i] == expected, "packed cksum identity output should equal source XOR")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_muladd_multi_packed_first_matches_zeroed_reference() {
#if defined(__aarch64__)
  if (!aarch64_xor_jit_method_available()) return true;
  auto src0 = make_bytes(2 * kBlockBytes);
  auto src1 = make_block();
  src1.resize(2 * kBlockBytes);
  for (size_t i = kBlockBytes; i < src1.size(); i++)
    src1[i] ^= static_cast<uint8_t>(0x5au + i);
  std::vector<uint8_t> preparedPacked(2 * src0.size(), 0);
  for (size_t block = 0; block < src0.size(); block += kBlockBytes) {
    size_t packedOffset = (block / kBlockBytes) * 2 * kBlockBytes;
    gf16_xor_prepare_aarch64(preparedPacked.data() + packedOffset, src0.data() + block, kBlockBytes);
    gf16_xor_prepare_aarch64(preparedPacked.data() + packedOffset + kBlockBytes, src1.data() + block, kBlockBytes);
  }
  Galois16Mul gf(GF16_XOR_JIT_AARCH64);
  void* mutScratch = gf.mutScratch_alloc();
  if (!require(mutScratch != nullptr, "packed first-op test should allocate mutable scratch")) return false;
  const uint16_t coeffs[2] = {1u, 0x2345u};
  std::vector<uint8_t> reference(src0.size(), 0);
  std::vector<uint8_t> firstPacked(src0.size(), 0xa5);
  std::vector<uint8_t> referencePf(src0.size(), 0);
  std::vector<uint8_t> firstPackpf(src0.size(), 0x3c);
  gf.mul_add_multi_packed(2, 2, reference.data(), preparedPacked.data(), reference.size(), coeffs, mutScratch);
  gf.mul_add_multi_packed_first(2, 2, firstPacked.data(), preparedPacked.data(), firstPacked.size(), coeffs, mutScratch);
  gf.mul_add_multi_packpf(2, 2, referencePf.data(), preparedPacked.data(), referencePf.size(), coeffs, mutScratch, preparedPacked.data(), referencePf.data());
  gf.mul_add_multi_packpf_first(2, 2, firstPackpf.data(), preparedPacked.data(), firstPackpf.size(), coeffs, mutScratch, preparedPacked.data(), firstPackpf.data());
  gf.mutScratch_free(mutScratch);
  if (!require(firstPacked == reference, "packed first-op path should match zeroed packed mul_add reference")) return false;
  if (!require(firstPackpf == referencePf, "packpf first-op path should match zeroed packpf mul_add reference")) return false;
  return true;
#else
  return true;
#endif
}

}  // namespace

int main() {
  gfmat_init();
  if (!test_prepare_finish_against_scalar_reference()) return 1;
  if (!test_prepare_finish_roundtrip()) return 1;
  if (!test_lane_order()) return 1;
  if (!test_dependency_builder()) return 1;
  if (!test_replace_word()) return 1;
  if (!test_mul_matches_reference()) return 1;
  if (!test_mul_insitu_matches_reference()) return 1;
  if (!test_muladd_matches_reference()) return 1;
  if (!test_muladd_coefficient_one_matches_xor()) return 1;
  if (!test_mul_coefficient_one_matches_copy()) return 1;
  if (!test_coefficient_zero_paths()) return 1;
  if (!test_runtime_scratch_matches_direct_path()) return 1;
  if (!test_single_region_mutscratch_matches_direct_path()) return 1;
  if (!test_single_region_jit_reuse_after_multi()) return 1;
  if (!test_muladd_multi_matches_reference()) return 1;
  if (!test_muladd_multi_coefficient_one_matches_reference()) return 1;
  if (!test_muladd_multi_chunked_matches_reference()) return 1;
  if (!test_muladd_multi_chunked_surface_variants_match_reference()) return 1;
  if (!test_muladd_multi_stridepf_matches_reference()) return 1;
  if (!test_muladd_multi_packed_matches_reference()) return 1;
  if (!test_muladd_multi_packpf_matches_reference()) return 1;
  if (!test_multi_region_mutscratch_matches_direct_path()) return 1;
  if (!test_multi_region_jit_reuse_after_single()) return 1;
  if (!test_galois16mul_aarch64_method()) return 1;
  if (!test_galois16mul_aarch64_default_selection()) return 1;
  if (!test_aarch64_jit_unavailable_fallback()) return 1;
  if (!test_aarch64_transform_xor_layout()) return 1;
  if (!test_muladd_multi_packed_first_matches_zeroed_reference()) return 1;
  if (!test_direct_packed_aarch64_xorjit_roundtrip()) return 1;
  if (!test_prepare_packed_cksum_aarch64_interleaves_inputs()) return 1;
  if (!test_packed_cksum_first_op_xorjit_vs_clmul()) return 1;
  if (!test_controller_cpu_aarch64_xorjit_roundtrip()) return 1;
  if (!test_controller_cpu_auto_aarch64_selection()) return 1;
  if (!test_controller_cpu_xorjit_matches_clmul_for_first_batch()) return 1;
  if (!test_controller_cpu_xorjit_matches_clmul_for_multi_output_batch()) return 1;
  if (!test_controller_cpu_xorjit_matches_clmul_for_multi_output_batch_threaded()) return 1;
  if (!test_controller_cpu_xorjit_matches_clmul_for_creator_style_batches()) return 1;
  if (!test_par2proc_xorjit_matches_clmul_for_creator_style_batches()) return 1;
  if (!test_galois16mul_aarch64_partial_packsum()) return 1;
  std::cout << "SUCCESS: gf16_xor_test complete." << std::endl;
  return 0;
}
