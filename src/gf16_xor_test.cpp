#include "libpar2internal.h"

#include "parpar/gf16/controller_cpu.h"
#include "parpar/gf16/gf16_global.h"
#include "parpar/gf16/gf16mul.h"
#include "parpar/gf16/gf16_xor.h"

#include <algorithm>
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
  gf16_xor_finish_aarch64(prepared.data(), prepared.size());
  auto* words = reinterpret_cast<const uint16_t*>(prepared.data());
  if (!require(words[9] == 0xa55au, "replace_word should update the requested logical word")) return false;
  for (size_t i = 0; i < kWords; i++) {
    if (i == 9) continue;
    if (!require(words[i] == 0, "replace_word should not disturb other words")) return false;
  }
  return true;
#else
  return true;
#endif
}

bool test_program_interpreter_matches_reference() {
#if defined(__aarch64__)
  auto srcBytes = make_block();
  auto dstBytes = make_block();
  std::rotate(dstBytes.begin(), dstBytes.begin() + 9, dstBytes.end());

  std::vector<uint16_t> srcWords(kWords);
  std::vector<uint16_t> dstWords(kWords);
  std::memcpy(srcWords.data(), srcBytes.data(), srcBytes.size());
  std::memcpy(dstWords.data(), dstBytes.data(), dstBytes.size());

  auto preparedSrc = srcBytes;
  auto preparedSet = dstBytes;
  auto preparedApply = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(preparedSet.data(), dstBytes.data(), preparedSet.size());
  gf16_xor_prepare_aarch64(preparedApply.data(), dstBytes.data(), preparedApply.size());

  gf16_xor_aarch64_program setProgram{};
  gf16_xor_aarch64_program applyProgram{};
  gf16_xor_aarch64_certificate setCertificate{};
  gf16_xor_aarch64_certificate applyCertificate{};
  gf16_xor_aarch64_certificate setBuiltCertificate{};
  gf16_xor_aarch64_certificate applyBuiltCertificate{};
  unsigned setOps = gf16_xor_aarch64_build_program_set(0x1234u, &setProgram);
  unsigned applyOps = gf16_xor_aarch64_build_program_apply(0x1234u, &applyProgram);
  unsigned setBuiltOps = gf16_xor_aarch64_build_certificate_set(0x1234u, &setBuiltCertificate);
  unsigned applyBuiltOps = gf16_xor_aarch64_build_certificate_apply(0x1234u, &applyBuiltCertificate);
  if (!require(setOps == setProgram.opCount, "set program builder should report the stored op count")) return false;
  if (!require(applyOps == applyProgram.opCount, "apply program builder should report the stored op count")) return false;
  if (!require(setBuiltOps == setBuiltCertificate.opCount, "built set certificate builder should report the stored op count")) return false;
  if (!require(applyBuiltOps == applyBuiltCertificate.opCount, "built apply certificate builder should report the stored op count")) return false;
  if (!require(setOps <= GF16_XOR_AARCH64_MAX_OPS, "set program exceeds max op count")) return false;
  if (!require(applyOps <= GF16_XOR_AARCH64_MAX_OPS, "apply program exceeds max op count")) return false;
  if (!require(setBuiltOps == setOps, "built set certificate op count should match encoded program")) return false;
  if (!require(applyBuiltOps == applyOps, "built apply certificate op count should match encoded program")) return false;
  for (unsigned i = 0; i < setOps; i++) {
    if (!require(setProgram.ops[i].kind == GF16_XOR_AARCH64_OP_MOV || setProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR2 ||
                 setProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR3,
                 "set program should only use MOV/XOR2/XOR3")) return false;
  }
  for (unsigned i = 0; i < applyOps; i++) {
    if (!require(applyProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR2 || applyProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR3,
                 "apply program should only use XOR2/XOR3")) return false;
  }
  gf16_xor_aarch64_encode_program(&setProgram, &setCertificate);
  gf16_xor_aarch64_encode_program(&applyProgram, &applyCertificate);
  if (!require(setCertificate.opCount == setProgram.opCount, "set certificate should preserve op count")) return false;
  if (!require(applyCertificate.opCount == applyProgram.opCount, "apply certificate should preserve op count")) return false;
  for (unsigned i = 0; i < setOps; i++) {
    if (!require(setBuiltCertificate.ops[i] == setCertificate.ops[i], "built set certificate should match encoded program")) return false;
  }
  for (unsigned i = 0; i < applyOps; i++) {
    if (!require(applyBuiltCertificate.ops[i] == applyCertificate.ops[i], "built apply certificate should match encoded program")) return false;
  }

  gf16_xor_aarch64_execute_program_set(&setProgram, preparedSet.data(), preparedSrc.data());
  gf16_xor_aarch64_execute_program_apply(&applyProgram, preparedApply.data(), preparedSrc.data());
  auto preparedSetCert = dstBytes;
  auto preparedApplyCert = dstBytes;
  auto preparedSetBuiltCert = dstBytes;
  auto preparedApplyBuiltCert = dstBytes;
  gf16_xor_prepare_aarch64(preparedSetCert.data(), dstBytes.data(), preparedSetCert.size());
  gf16_xor_prepare_aarch64(preparedApplyCert.data(), dstBytes.data(), preparedApplyCert.size());
  gf16_xor_prepare_aarch64(preparedSetBuiltCert.data(), dstBytes.data(), preparedSetBuiltCert.size());
  gf16_xor_prepare_aarch64(preparedApplyBuiltCert.data(), dstBytes.data(), preparedApplyBuiltCert.size());
  gf16_xor_aarch64_execute_certificate_set(&setCertificate, preparedSetCert.data(), preparedSrc.data());
  gf16_xor_aarch64_execute_certificate_apply(&applyCertificate, preparedApplyCert.data(), preparedSrc.data());
  gf16_xor_aarch64_execute_certificate_set(&setBuiltCertificate, preparedSetBuiltCert.data(), preparedSrc.data());
  gf16_xor_aarch64_execute_certificate_apply(&applyBuiltCertificate, preparedApplyBuiltCert.data(), preparedSrc.data());
  gf16_xor_finish_aarch64(preparedSet.data(), preparedSet.size());
  gf16_xor_finish_aarch64(preparedApply.data(), preparedApply.size());
  gf16_xor_finish_aarch64(preparedSetCert.data(), preparedSetCert.size());
  gf16_xor_finish_aarch64(preparedApplyCert.data(), preparedApplyCert.size());
  gf16_xor_finish_aarch64(preparedSetBuiltCert.data(), preparedSetBuiltCert.size());
  gf16_xor_finish_aarch64(preparedApplyBuiltCert.data(), preparedApplyBuiltCert.size());

  auto* setWords = reinterpret_cast<const uint16_t*>(preparedSet.data());
  auto* applyWords = reinterpret_cast<const uint16_t*>(preparedApply.data());
  auto* setCertWords = reinterpret_cast<const uint16_t*>(preparedSetCert.data());
  auto* applyCertWords = reinterpret_cast<const uint16_t*>(preparedApplyCert.data());
  auto* setBuiltCertWords = reinterpret_cast<const uint16_t*>(preparedSetBuiltCert.data());
  auto* applyBuiltCertWords = reinterpret_cast<const uint16_t*>(preparedApplyBuiltCert.data());
  for (size_t i = 0; i < kWords; i++) {
    uint16_t expectedSet = gf16_mul_ref(srcWords[i], 0x1234u);
    uint16_t expectedApply = static_cast<uint16_t>(dstWords[i] ^ expectedSet);
    if (!require(setWords[i] == expectedSet, "interpreted SET program mismatch")) return false;
    if (!require(applyWords[i] == expectedApply, "interpreted APPLY program mismatch")) return false;
    if (!require(setCertWords[i] == expectedSet, "encoded SET certificate mismatch")) return false;
    if (!require(applyCertWords[i] == expectedApply, "encoded APPLY certificate mismatch")) return false;
    if (!require(setBuiltCertWords[i] == expectedSet, "built SET certificate mismatch")) return false;
    if (!require(applyBuiltCertWords[i] == expectedApply, "built APPLY certificate mismatch")) return false;
  }

  gf16_xor_aarch64_program zeroProgram{};
  gf16_xor_aarch64_certificate zeroCertificate{};
  if (!require(gf16_xor_aarch64_build_program_set(0, &zeroProgram) == 0, "zero SET coefficient should build an empty program")) return false;
  if (!require(gf16_xor_aarch64_build_program_apply(0, &zeroProgram) == 0, "zero APPLY coefficient should build an empty program")) return false;
  if (!require(gf16_xor_aarch64_build_certificate_set(0, &zeroCertificate) == 0, "zero SET coefficient should build an empty certificate")) return false;
  if (!require(gf16_xor_aarch64_build_certificate_apply(0, &zeroCertificate) == 0, "zero APPLY coefficient should build an empty certificate")) return false;
  return true;
#else
  return true;
#endif
}

bool test_builder_emits_xor3() {
#if defined(__aarch64__)
  bool foundSetXor3 = false;
  bool foundApplyXor3 = false;
  for (uint32_t coeff = 1; coeff <= 0xffffu && (!foundSetXor3 || !foundApplyXor3); coeff++) {
    gf16_xor_aarch64_program setProgram{};
    gf16_xor_aarch64_program applyProgram{};
    gf16_xor_aarch64_build_program_set(static_cast<uint16_t>(coeff), &setProgram);
    gf16_xor_aarch64_build_program_apply(static_cast<uint16_t>(coeff), &applyProgram);
    for (unsigned i = 0; i < setProgram.opCount; i++) {
      if (setProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR3) foundSetXor3 = true;
    }
    for (unsigned i = 0; i < applyProgram.opCount; i++) {
      if (applyProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR3) foundApplyXor3 = true;
    }
  }
  if (!require(foundSetXor3, "set builder should emit XOR3 for at least one coefficient")) return false;
  if (!require(foundApplyXor3, "apply builder should emit XOR3 for at least one coefficient")) return false;
  return true;
#else
  return true;
#endif
}

bool test_builder_chains_xor3_pairs() {
#if defined(__aarch64__)
  bool foundSetChainedXor3 = false;
  bool foundApplyChainedXor3 = false;
  for (uint32_t coeff = 1; coeff <= 0xffffu && (!foundSetChainedXor3 || !foundApplyChainedXor3); coeff++) {
    gf16_xor_aarch64_program setProgram{};
    gf16_xor_aarch64_program applyProgram{};
    gf16_xor_aarch64_build_program_set(static_cast<uint16_t>(coeff), &setProgram);
    gf16_xor_aarch64_build_program_apply(static_cast<uint16_t>(coeff), &applyProgram);
    for (unsigned i = 1; i < setProgram.opCount; i++) {
      if (setProgram.ops[i - 1].kind == GF16_XOR_AARCH64_OP_XOR3 &&
          setProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR3 &&
          setProgram.ops[i - 1].dst == setProgram.ops[i].dst &&
          setProgram.ops[i].src1 == setProgram.ops[i].dst) {
        foundSetChainedXor3 = true;
      }
    }
    for (unsigned i = 1; i < applyProgram.opCount; i++) {
      if (applyProgram.ops[i - 1].kind == GF16_XOR_AARCH64_OP_XOR3 &&
          applyProgram.ops[i].kind == GF16_XOR_AARCH64_OP_XOR3 &&
          applyProgram.ops[i - 1].dst == applyProgram.ops[i].dst &&
          applyProgram.ops[i].src1 == applyProgram.ops[i].dst) {
        foundApplyChainedXor3 = true;
      }
    }
  }
  if (!require(foundSetChainedXor3, "set builder should chain XOR3 pairs for at least one coefficient")) return false;
  if (!require(foundApplyChainedXor3, "apply builder should chain XOR3 pairs for at least one coefficient")) return false;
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

  Galois16Mul gf(GF16_XOR_JIT_AARCH64);
  gf.mul_add(preparedDst.data(), preparedSrc.data(), preparedDst.size(), 1, nullptr);
  gf.mul_add_pf(preparedPfDst.data(), preparedSrc.data(), preparedPfDst.size(), 1, nullptr, preparedSrc.data());
  gf.finish(preparedDst.data(), preparedDst.size());
  gf.finish(preparedPfDst.data(), preparedPfDst.size());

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

bool test_single_region_mutscratch_matches_interpreter() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto srcBytes = make_bytes(kBlockBytes * 3);
  auto dstBytes = make_bytes(kBlockBytes * 3);
  std::rotate(dstBytes.begin(), dstBytes.begin() + 23, dstBytes.end());

  auto preparedSrc = srcBytes;
  auto preparedMulInterp = srcBytes;
  auto preparedMulJit = srcBytes;
  auto preparedMulInsituInterp = srcBytes;
  auto preparedMulInsituJit = srcBytes;
  auto preparedApplyInterp = dstBytes;
  auto preparedApplyJit = dstBytes;
  auto preparedApplyPfInterp = dstBytes;
  auto preparedApplyPfJit = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(preparedMulInterp.data(), srcBytes.data(), preparedMulInterp.size());
  gf16_xor_prepare_aarch64(preparedMulJit.data(), srcBytes.data(), preparedMulJit.size());
  gf16_xor_prepare_aarch64(preparedMulInsituInterp.data(), srcBytes.data(), preparedMulInsituInterp.size());
  gf16_xor_prepare_aarch64(preparedMulInsituJit.data(), srcBytes.data(), preparedMulInsituJit.size());
  gf16_xor_prepare_aarch64(preparedApplyInterp.data(), dstBytes.data(), preparedApplyInterp.size());
  gf16_xor_prepare_aarch64(preparedApplyJit.data(), dstBytes.data(), preparedApplyJit.size());
  gf16_xor_prepare_aarch64(preparedApplyPfInterp.data(), dstBytes.data(), preparedApplyPfInterp.size());
  gf16_xor_prepare_aarch64(preparedApplyPfJit.data(), dstBytes.data(), preparedApplyPfJit.size());

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "single-region mutScratch should allocate")) return false;

  gf16_xor_jit_mul_aarch64(nullptr, preparedMulInterp.data(), preparedSrc.data(), preparedMulInterp.size(), 0x1234u, nullptr);
  gf16_xor_jit_mul_aarch64(nullptr, preparedMulJit.data(), preparedSrc.data(), preparedMulJit.size(), 0x1234u, mutScratch);
  if (!require(preparedMulJit == preparedMulInterp, "mutScratch _mul path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_mul_aarch64(nullptr, preparedMulInsituInterp.data(), preparedMulInsituInterp.data(), preparedMulInsituInterp.size(), 0x1234u, nullptr);
  gf16_xor_jit_mul_aarch64(nullptr, preparedMulInsituJit.data(), preparedMulInsituJit.data(), preparedMulInsituJit.size(), 0x1234u, mutScratch);
  if (!require(preparedMulInsituJit == preparedMulInsituInterp, "in-situ mutScratch _mul should match interpreter semantics")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_muladd_aarch64(nullptr, preparedApplyInterp.data(), preparedSrc.data(), preparedApplyInterp.size(), 0x4455u, nullptr);
  gf16_xor_jit_muladd_aarch64(nullptr, preparedApplyJit.data(), preparedSrc.data(), preparedApplyJit.size(), 0x4455u, mutScratch);
  if (!require(preparedApplyJit == preparedApplyInterp, "mutScratch _mul_add path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_muladd_prefetch_aarch64(nullptr, preparedApplyPfInterp.data(), preparedSrc.data(), preparedApplyPfInterp.size(), 0x4455u, nullptr, preparedSrc.data());
  gf16_xor_jit_muladd_prefetch_aarch64(nullptr, preparedApplyPfJit.data(), preparedSrc.data(), preparedApplyPfJit.size(), 0x4455u, mutScratch, preparedSrc.data());
  if (!require(preparedApplyPfJit == preparedApplyPfInterp, "mutScratch _mul_add_prefetch path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_single_region_cached_coefficient_reuse() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "single-region cached coefficient mutScratch should allocate")) return false;

  auto srcA = make_bytes(3 * kBlockBytes);
  auto srcB = make_bytes(3 * kBlockBytes);
  auto dst = make_bytes(3 * kBlockBytes);
  std::rotate(srcA.begin(), srcA.begin() + 5, srcA.end());
  std::rotate(srcB.begin(), srcB.begin() + 27, srcB.end());
  std::reverse(dst.begin(), dst.end());

  auto preparedSrcA = srcA;
  auto preparedSrcB = srcB;
  gf16_xor_prepare_aarch64(preparedSrcA.data(), srcA.data(), preparedSrcA.size());
  gf16_xor_prepare_aarch64(preparedSrcB.data(), srcB.data(), preparedSrcB.size());

  {
    auto warm = dst;
    gf16_xor_prepare_aarch64(warm.data(), dst.data(), warm.size());
    gf16_xor_jit_muladd_aarch64(nullptr, warm.data(), preparedSrcA.data(), warm.size(), 0x1234u, mutScratch);
    gf16_xor_jit_muladd_aarch64(nullptr, warm.data(), preparedSrcB.data(), warm.size(), 0x4455u, mutScratch);
    gf16_xor_jit_mul_aarch64(nullptr, warm.data(), preparedSrcA.data(), warm.size(), 0x2223u, mutScratch);
  }

  auto applyDirect = dst;
  auto applyJit = dst;
  gf16_xor_prepare_aarch64(applyDirect.data(), dst.data(), applyDirect.size());
  gf16_xor_prepare_aarch64(applyJit.data(), dst.data(), applyJit.size());
  gf16_xor_jit_muladd_aarch64(nullptr, applyDirect.data(), preparedSrcA.data(), applyDirect.size(), 0x1234u, nullptr);
  gf16_xor_jit_muladd_aarch64(nullptr, applyJit.data(), preparedSrcA.data(), applyJit.size(), 0x1234u, mutScratch);
  if (!require(applyJit == applyDirect, "cached single-region APPLY should match direct execution")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  auto setDirect = srcB;
  auto setJit = srcB;
  gf16_xor_prepare_aarch64(setDirect.data(), srcB.data(), setDirect.size());
  gf16_xor_prepare_aarch64(setJit.data(), srcB.data(), setJit.size());
  gf16_xor_jit_mul_aarch64(nullptr, setDirect.data(), preparedSrcB.data(), setDirect.size(), 0x2223u, nullptr);
  gf16_xor_jit_mul_aarch64(nullptr, setJit.data(), preparedSrcB.data(), setJit.size(), 0x2223u, mutScratch);
  if (!require(setJit == setDirect, "cached single-region SET should match direct execution")) {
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
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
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

  return require(jit == direct, "single-region JIT cache should survive multi-path invalidation");
#else
  return true;
#endif
}

std::vector<uint16_t> load_words(const std::vector<uint8_t>& bytes) {
  std::vector<uint16_t> words(bytes.size() / sizeof(uint16_t));
  std::memcpy(words.data(), bytes.data(), bytes.size());
  return words;
}

uint32_t pack_op(uint8_t kind, uint8_t dst, uint8_t src1, uint8_t src2 = 0, uint8_t src3 = 0) {
  return static_cast<uint32_t>(kind) |
         (static_cast<uint32_t>(dst) << 2) |
         (static_cast<uint32_t>(src1) << 6) |
         (static_cast<uint32_t>(src2) << 11) |
         (static_cast<uint32_t>(src3) << 16);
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

bool test_multi_region_mutscratch_matches_interpreter() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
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

  auto multiInterp = dst;
  auto multiJit = dst;
  gf16_xor_prepare_aarch64(multiInterp.data(), dst.data(), multiInterp.size());
  gf16_xor_prepare_aarch64(multiJit.data(), dst.data(), multiJit.size());
  const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiInterp.data(), srcPtrs, multiInterp.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, multiJit.data(), srcPtrs, multiJit.size(), coeffs, mutScratch);
  if (!require(multiJit == multiInterp, "mutScratch multi path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  std::vector<uint8_t> preparedStride(2 * src0.size());
  gf16_xor_prepare_aarch64(preparedStride.data(), src0.data(), src0.size());
  gf16_xor_prepare_aarch64(preparedStride.data() + src0.size(), src1.data(), src1.size());
  auto strideInterp = dst;
  auto strideJit = dst;
  gf16_xor_prepare_aarch64(strideInterp.data(), dst.data(), strideInterp.size());
  gf16_xor_prepare_aarch64(strideJit.data(), dst.data(), strideJit.size());
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, src0.size(), strideInterp.data(), preparedStride.data(), strideInterp.size(), coeffs, nullptr, preparedStride.data());
  gf16_xor_jit_muladd_multi_stridepf_aarch64(nullptr, 2, src0.size(), strideJit.data(), preparedStride.data(), strideJit.size(), coeffs, mutScratch, preparedStride.data());
  if (!require(strideJit == strideInterp, "mutScratch stridepf path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  std::vector<uint8_t> packed(2 * src0.size());
  for (size_t block = 0; block < src0.size(); block += kBlockBytes) {
    size_t packedOffset = (block / kBlockBytes) * 2 * kBlockBytes;
    gf16_xor_prepare_aarch64(packed.data() + packedOffset, src0.data() + block, kBlockBytes);
    gf16_xor_prepare_aarch64(packed.data() + packedOffset + kBlockBytes, src1.data() + block, kBlockBytes);
  }
  auto packedInterp = dst;
  auto packedJit = dst;
  gf16_xor_prepare_aarch64(packedInterp.data(), dst.data(), packedInterp.size());
  gf16_xor_prepare_aarch64(packedJit.data(), dst.data(), packedJit.size());
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, packedInterp.data(), packed.data(), packedInterp.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_packed_aarch64(nullptr, 2, 2, packedJit.data(), packed.data(), packedJit.size(), coeffs, mutScratch);
  if (!require(packedJit == packedInterp, "mutScratch packed path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  auto packpfInterp = dst;
  auto packpfJit = dst;
  gf16_xor_prepare_aarch64(packpfInterp.data(), dst.data(), packpfInterp.size());
  gf16_xor_prepare_aarch64(packpfJit.data(), dst.data(), packpfJit.size());
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, packpfInterp.data(), packed.data(), packpfInterp.size(), coeffs, nullptr, packed.data(), packpfInterp.data());
  gf16_xor_jit_muladd_multi_packpf_aarch64(nullptr, 2, 2, packpfJit.data(), packed.data(), packpfJit.size(), coeffs, mutScratch, packed.data(), packpfJit.data());
  if (!require(packpfJit == packpfInterp, "mutScratch packpf path should match interpreter fallback exactly")) {
    gf16_xor_jit_uninit_aarch64(mutScratch);
    return false;
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_multi_region_repeated_coefficients() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto src0 = make_bytes(3 * kBlockBytes);
  auto src1 = make_bytes(3 * kBlockBytes);
  auto dst = make_bytes(3 * kBlockBytes);
  std::rotate(src1.begin(), src1.begin() + 19, src1.end());

  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  auto direct = dst;
  auto jit = dst;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
  gf16_xor_prepare_aarch64(direct.data(), dst.data(), direct.size());
  gf16_xor_prepare_aarch64(jit.data(), dst.data(), jit.size());

  const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
  const uint16_t coeffs[2] = {0x3456u, 0x3456u};

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "repeated-coefficient mutScratch should allocate")) return false;

  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, direct.data(), srcPtrs, direct.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, jit.data(), srcPtrs, jit.size(), coeffs, mutScratch);
  gf16_xor_jit_uninit_aarch64(mutScratch);

  return require(jit == direct, "repeated-coefficient multi path should match direct execution");
#else
  return true;
#endif
}

bool test_multi_region_cached_jit_reuse() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  const uint16_t coeffs[2] = {0x1234u, 0x2201u};
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "cached multi JIT mutScratch should allocate")) return false;

  for (unsigned round = 0; round < 2; round++) {
    auto src0 = make_bytes(3 * kBlockBytes);
    auto src1 = make_bytes(3 * kBlockBytes);
    auto dst = make_bytes(3 * kBlockBytes);
    std::rotate(src0.begin(), src0.begin() + (round ? 23 : 11), src0.end());
    std::rotate(src1.begin(), src1.begin() + (round ? 41 : 17), src1.end());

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
    if (!require(jit == direct, "cached multi JIT reuse should match direct execution")) {
      gf16_xor_jit_uninit_aarch64(mutScratch);
      return false;
    }
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_multi_region_partial_coefficient_reuse() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "partial coefficient reuse mutScratch should allocate")) return false;

  {
    auto src0 = make_bytes(3 * kBlockBytes);
    auto src1 = make_bytes(3 * kBlockBytes);
    auto src2 = make_bytes(3 * kBlockBytes);
    auto dst = make_bytes(3 * kBlockBytes);
    std::rotate(src1.begin(), src1.begin() + 7, src1.end());
    std::rotate(src2.begin(), src2.begin() + 13, src2.end());

    auto preparedSrc0 = src0;
    auto preparedSrc1 = src1;
    auto preparedSrc2 = src2;
    auto preparedDst = dst;
    gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
    gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
    gf16_xor_prepare_aarch64(preparedSrc2.data(), src2.data(), preparedSrc2.size());
    gf16_xor_prepare_aarch64(preparedDst.data(), dst.data(), preparedDst.size());

    const void* srcPtrs[3] = {preparedSrc0.data(), preparedSrc1.data(), preparedSrc2.data()};
    const uint16_t coeffs[3] = {0x1201u, 0x3345u, 0x5567u};
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 3, 0, preparedDst.data(), srcPtrs, preparedDst.size(), coeffs, mutScratch);
  }

  auto src0 = make_bytes(3 * kBlockBytes);
  auto src1 = make_bytes(3 * kBlockBytes);
  auto src2 = make_bytes(3 * kBlockBytes);
  auto src3 = make_bytes(3 * kBlockBytes);
  auto dst = make_bytes(3 * kBlockBytes);
  std::rotate(src0.begin(), src0.begin() + 29, src0.end());
  std::rotate(src1.begin(), src1.begin() + 37, src1.end());
  std::rotate(src2.begin(), src2.begin() + 43, src2.end());
  std::rotate(src3.begin(), src3.begin() + 53, src3.end());

  auto preparedSrc0 = src0;
  auto preparedSrc1 = src1;
  auto preparedSrc2 = src2;
  auto preparedSrc3 = src3;
  auto direct = dst;
  auto jit = dst;
  gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
  gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
  gf16_xor_prepare_aarch64(preparedSrc2.data(), src2.data(), preparedSrc2.size());
  gf16_xor_prepare_aarch64(preparedSrc3.data(), src3.data(), preparedSrc3.size());
  gf16_xor_prepare_aarch64(direct.data(), dst.data(), direct.size());
  gf16_xor_prepare_aarch64(jit.data(), dst.data(), jit.size());

  const void* srcPtrs[4] = {preparedSrc0.data(), preparedSrc1.data(), preparedSrc2.data(), preparedSrc3.data()};
  const uint16_t coeffs[4] = {0x0000u, 0x3345u, 0x5567u, 0x7789u};
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 4, 0, direct.data(), srcPtrs, direct.size(), coeffs, nullptr);
  gf16_xor_jit_muladd_multi_aarch64(nullptr, 4, 0, jit.data(), srcPtrs, jit.size(), coeffs, mutScratch);
  gf16_xor_jit_uninit_aarch64(mutScratch);

  return require(jit == direct, "partial coefficient reuse should match direct execution");
#else
  return true;
#endif
}

bool test_multi_region_jit_reuse_after_single() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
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

  return require(jit == direct, "multi-region JIT cache should survive single-region overwrite");
#else
  return true;
#endif
}

bool test_multi_region_two_key_jit_reuse() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "two-key multi-region JIT mutScratch should allocate")) return false;

  const uint16_t coeffsA[2] = {0x1234u, 0x2201u};
  const uint16_t coeffsB[2] = {0x3345u, 0x5567u};
  for (unsigned round = 0; round < 4; round++) {
    auto src0 = make_bytes(3 * kBlockBytes);
    auto src1 = make_bytes(3 * kBlockBytes);
    auto dst = make_bytes(3 * kBlockBytes);
    std::rotate(src0.begin(), src0.begin() + (7 + round * 9), src0.end());
    std::rotate(src1.begin(), src1.begin() + (13 + round * 11), src1.end());

    auto preparedSrc0 = src0;
    auto preparedSrc1 = src1;
    auto direct = dst;
    auto jit = dst;
    gf16_xor_prepare_aarch64(preparedSrc0.data(), src0.data(), preparedSrc0.size());
    gf16_xor_prepare_aarch64(preparedSrc1.data(), src1.data(), preparedSrc1.size());
    gf16_xor_prepare_aarch64(direct.data(), dst.data(), direct.size());
    gf16_xor_prepare_aarch64(jit.data(), dst.data(), jit.size());

    const void* srcPtrs[2] = {preparedSrc0.data(), preparedSrc1.data()};
    const uint16_t* coeffs = (round & 1) ? coeffsB : coeffsA;
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, direct.data(), srcPtrs, direct.size(), coeffs, nullptr);
    gf16_xor_jit_muladd_multi_aarch64(nullptr, 2, 0, jit.data(), srcPtrs, jit.size(), coeffs, mutScratch);
    if (!require(jit == direct, "two-key multi-region JIT reuse should match direct execution")) {
      gf16_xor_jit_uninit_aarch64(mutScratch);
      return false;
    }
  }

  gf16_xor_jit_uninit_aarch64(mutScratch);
  return true;
#else
  return true;
#endif
}

bool test_manual_multi_jit_certificate() {
#if defined(__APPLE__) && defined(__aarch64__)
  auto srcBytes = make_bytes(2 * kBlockBytes);
  auto dstBytes = make_bytes(2 * kBlockBytes);
  auto preparedSrc = srcBytes;
  auto expected = dstBytes;
  auto actual = dstBytes;
  gf16_xor_prepare_aarch64(preparedSrc.data(), srcBytes.data(), preparedSrc.size());
  gf16_xor_prepare_aarch64(expected.data(), dstBytes.data(), expected.size());
  gf16_xor_prepare_aarch64(actual.data(), dstBytes.data(), actual.size());

  gf16_xor_aarch64_certificate cert{};
  cert.opCount = 5;
  cert.ops[0] = pack_op(GF16_XOR_AARCH64_OP_MOV, 0, 16);
  cert.ops[1] = pack_op(GF16_XOR_AARCH64_OP_XOR2, 1, 0, 17);
  cert.ops[2] = pack_op(GF16_XOR_AARCH64_OP_XOR3, 2, 18, 19, 20);
  cert.ops[3] = pack_op(GF16_XOR_AARCH64_OP_MOV, 3, 2);
  cert.ops[4] = pack_op(GF16_XOR_AARCH64_OP_XOR2, 4, 3, 21);

  for (size_t offset = 0; offset < expected.size(); offset += kBlockBytes)
    gf16_xor_aarch64_execute_certificate_apply(&cert, expected.data() + offset, preparedSrc.data() + offset);

  void* mutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(mutScratch != nullptr, "manual multi JIT mutScratch should allocate")) return false;
  const gf16_xor_aarch64_certificate* certs[1] = {&cert};
  const void* srcPtrs[1] = {preparedSrc.data()};
  bool ok = gf16_xor_aarch64_test_multi_jit(mutScratch, 1, certs, 1, actual.data(), srcPtrs, actual.size()) != 0;
  gf16_xor_jit_uninit_aarch64(mutScratch);
  if (!require(ok, "manual multi JIT certificate should emit successfully")) return false;
  return require(actual == expected, "manual multi JIT certificate should match interpreter execution");
#else
  return true;
#endif
}

bool test_galois16mul_aarch64_method() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto methods = Galois16Mul::availableMethods(false);
  if (!require(std::find(methods.begin(), methods.end(), GF16_XOR_JIT_AARCH64) != methods.end(),
               "GF16_XOR_JIT_AARCH64 should be listed as available on Apple arm64")) {
    return false;
  }

  void* rawMutScratch = gf16_xor_jit_init_mut_aarch64();
  if (!require(rawMutScratch != nullptr, "raw AArch64 XOR-JIT mutScratch allocation should succeed")) return false;
  gf16_xor_jit_uninit_aarch64(rawMutScratch);

  Galois16Mul gf(GF16_XOR_JIT_AARCH64);
  if (!require(gf.info().id == GF16_XOR_JIT_AARCH64, "explicit AArch64 XOR-JIT selection should stick")) return false;
  if (!require(gf.info().alignment == 16, "AArch64 XOR-JIT alignment should be 16")) return false;
  if (!require(gf.info().stride == kBlockBytes, "AArch64 XOR-JIT stride should be 256")) return false;
  if (!require(gf.info().cksumSize == 16, "AArch64 XOR-JIT checksum size should be 16")) return false;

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
#if defined(__APPLE__) && defined(__aarch64__)
  Galois16Methods selected = Galois16Mul::default_method(512 * 1024, 2, 1, false);
  if (!require(selected == GF16_XOR_JIT_AARCH64, "AArch64 XOR-JIT should be the default for large low-input Apple arm64 create paths")) return false;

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

bool test_aarch64_exact_xor_layout() {
#if defined(__APPLE__) && defined(__aarch64__)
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
#if defined(__APPLE__) && defined(__aarch64__)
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
#if defined(__APPLE__) && defined(__aarch64__)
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
#if defined(__APPLE__) && defined(__aarch64__)
  PAR2ProcCPU largeProc(2);
  largeProc.setSliceSize(512 * 1024);
  if (!require(largeProc.init(GF16_AUTO, 2), "PAR2ProcCPU auto init should succeed")) return false;
  if (!require(std::string(largeProc.getMethodName()) == Galois16Mul::methodToText(GF16_XOR_JIT_AARCH64),
               "PAR2ProcCPU auto init should pick AArch64 XOR-JIT for large low-input Apple arm64 create paths")) return false;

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

bool test_direct_packed_aarch64_xorjit_roundtrip() {
#if defined(__APPLE__) && defined(__aarch64__)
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

}  // namespace

int main() {
  gfmat_init();
  if (!test_prepare_finish_roundtrip()) return 1;
  if (!test_lane_order()) return 1;
  if (!test_dependency_builder()) return 1;
  if (!test_replace_word()) return 1;
  if (!test_program_interpreter_matches_reference()) return 1;
  if (!test_builder_emits_xor3()) return 1;
  if (!test_builder_chains_xor3_pairs()) return 1;
  if (!test_mul_matches_reference()) return 1;
  if (!test_mul_insitu_matches_reference()) return 1;
  if (!test_muladd_matches_reference()) return 1;
  if (!test_muladd_coefficient_one_matches_xor()) return 1;
  if (!test_runtime_scratch_matches_direct_path()) return 1;
  if (!test_single_region_mutscratch_matches_interpreter()) return 1;
  if (!test_single_region_cached_coefficient_reuse()) return 1;
  if (!test_single_region_jit_reuse_after_multi()) return 1;
  if (!test_muladd_multi_matches_reference()) return 1;
  if (!test_muladd_multi_coefficient_one_matches_reference()) return 1;
  if (!test_muladd_multi_stridepf_matches_reference()) return 1;
  if (!test_muladd_multi_packed_matches_reference()) return 1;
  if (!test_muladd_multi_packpf_matches_reference()) return 1;
  if (!test_multi_region_mutscratch_matches_interpreter()) return 1;
  if (!test_multi_region_repeated_coefficients()) return 1;
  if (!test_multi_region_cached_jit_reuse()) return 1;
  if (!test_multi_region_partial_coefficient_reuse()) return 1;
  if (!test_multi_region_jit_reuse_after_single()) return 1;
  if (!test_multi_region_two_key_jit_reuse()) return 1;
  if (!test_manual_multi_jit_certificate()) return 1;
  if (!test_galois16mul_aarch64_method()) return 1;
  if (!test_galois16mul_aarch64_default_selection()) return 1;
  if (!test_aarch64_exact_xor_layout()) return 1;
  if (!test_direct_packed_aarch64_xorjit_roundtrip()) return 1;
  if (!test_controller_cpu_aarch64_xorjit_roundtrip()) return 1;
  if (!test_controller_cpu_auto_aarch64_selection()) return 1;
  if (!test_galois16mul_aarch64_partial_packsum()) return 1;
  std::cout << "SUCCESS: gf16_xor_test complete." << std::endl;
  return 0;
}
