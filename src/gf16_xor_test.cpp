#include "libpar2internal.h"

#include "parpar/gf16/gf16_xor.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>

namespace {

constexpr size_t kBlockBytes = 256;
constexpr size_t kWords = 128;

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

}  // namespace

int main() {
  if (!test_prepare_finish_roundtrip()) return 1;
  if (!test_lane_order()) return 1;
  if (!test_replace_word()) return 1;
  std::cout << "SUCCESS: gf16_xor_test complete." << std::endl;
  return 0;
}
