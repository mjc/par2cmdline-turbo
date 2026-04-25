#include "libpar2internal.h"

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

std::vector<uint16_t> load_words(const std::vector<uint8_t>& bytes) {
  std::vector<uint16_t> words(kWords);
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

bool test_galois16mul_aarch64_method() {
#if defined(__APPLE__) && defined(__aarch64__) && defined(PARPAR_INVERT_SUPPORT)
  auto methods = Galois16Mul::availableMethods(false);
  if (!require(std::find(methods.begin(), methods.end(), GF16_XOR_JIT_AARCH64) != methods.end(),
               "GF16_XOR_JIT_AARCH64 should be listed as available on Apple arm64")) {
    return false;
  }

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

}  // namespace

int main() {
  if (!test_prepare_finish_roundtrip()) return 1;
  if (!test_lane_order()) return 1;
  if (!test_replace_word()) return 1;
  if (!test_mul_matches_reference()) return 1;
  if (!test_mul_insitu_matches_reference()) return 1;
  if (!test_muladd_matches_reference()) return 1;
  if (!test_muladd_multi_matches_reference()) return 1;
  if (!test_muladd_multi_stridepf_matches_reference()) return 1;
  if (!test_muladd_multi_packed_matches_reference()) return 1;
  if (!test_muladd_multi_packpf_matches_reference()) return 1;
  if (!test_galois16mul_aarch64_method()) return 1;
  std::cout << "SUCCESS: gf16_xor_test complete." << std::endl;
  return 0;
}
