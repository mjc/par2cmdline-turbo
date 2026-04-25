#include "libpar2internal.h"

#include "parpar/gf16/gf16_global.h"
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

}  // namespace

int main() {
  if (!test_prepare_finish_roundtrip()) return 1;
  if (!test_lane_order()) return 1;
  if (!test_replace_word()) return 1;
  if (!test_mul_matches_reference()) return 1;
  if (!test_mul_insitu_matches_reference()) return 1;
  if (!test_muladd_matches_reference()) return 1;
  std::cout << "SUCCESS: gf16_xor_test complete." << std::endl;
  return 0;
}
