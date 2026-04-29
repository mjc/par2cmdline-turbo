#include "../src/platform.h"

#if defined(PLATFORM_ARM) && defined(_MSC_VER) && defined(__clang__) && !defined(__ARM_FEATURE_CRC32)
// I don't think GYP provides a nice way to detect whether MSVC or clang-cl is being used, but it doesn't use clang-cl by default, so a warning here is probably sufficient
HEDLEY_WARNING("CRC32 acceleration is not enabled under ARM clang-cl by default; add `-march=armv8-a+crc` to additional compiler arguments to enable");
#endif

// disable CRC on GCC versions with broken arm_acle.h
#if defined(__ARM_FEATURE_CRC32) && defined(HEDLEY_GCC_VERSION)
# if !defined(__aarch64__) && HEDLEY_GCC_VERSION_CHECK(7,0,0) && !HEDLEY_GCC_VERSION_CHECK(8,1,1)
#  undef __ARM_FEATURE_CRC32
HEDLEY_WARNING("CRC32 acceleration has been disabled due to broken arm_acle.h shipped in GCC 7.0 - 8.1 [https://gcc.gnu.org/bugzilla/show_bug.cgi?id=81497]. If you need this feature, please use a different compiler or version of GCC");
# endif
# if defined(__aarch64__) && HEDLEY_GCC_VERSION_CHECK(9,4,0) && !HEDLEY_GCC_VERSION_CHECK(9,5,0)
#  undef __ARM_FEATURE_CRC32
HEDLEY_WARNING("CRC32 acceleration has been disabled due to broken arm_acle.h shipped in GCC 9.4 [https://gcc.gnu.org/bugzilla/show_bug.cgi?id=100985]. If you need this feature, please use a different compiler or version of GCC");
# endif
#endif

#if defined(__ARM_FEATURE_CRC32) && defined(__has_include)
# if !__has_include(<arm_acle.h>)
#  undef __ARM_FEATURE_CRC32
HEDLEY_WARNING("CRC32 acceleration has been disabled due to missing arm_acle.h");
# endif
#endif

#define HasherInput HasherInput_ARMCRC
#define CRC32Impl(n) n##_ARMCRC
#define MD5CRC(f) MD5CRC_##f##_ARMCRC
#define _FNMD5(f) f##_scalar
#define _FNMD5x2(f) f##_scalar
#define _FNCRC(f) f##_arm

#if defined(__ARM_FEATURE_CRC32) || (defined(_M_ARM64) && !defined(__clang__)) // MSVC doesn't support CRC for ARM32
# include "crc_arm.h"
# if defined(__aarch64__) && defined(PARPAR_EXPERIMENTAL_ARMCRC_FUSED_ASM)
static thread_local uint32_t* md5crc_fused_crc_state = NULL;
#  define MD5X2_ARM_ASM_FN md5_process_block_x2_armcrc_fused
#  define MD5X2_FUSED_CRC_STATE md5crc_fused_crc_state
#  include "md5x2-arm-asm.h"
#  undef MD5X2_FUSED_CRC_STATE
#  undef MD5X2_ARM_ASM_FN

static HEDLEY_ALWAYS_INLINE void md5crc_update_block_x2_arm_fused(void* crcState, void* md5State, const void* blockSrc, const void* fileSrc) {
	uint32_t crc = *(uint32_t*)crcState;
	const uint8_t* const data[] = {(const uint8_t*)blockSrc, (const uint8_t*)fileSrc};
	md5crc_fused_crc_state = &crc;
	md5_process_block_x2_armcrc_fused((uint32_t*)md5State, data, 0);
	md5crc_fused_crc_state = NULL;
	*(uint32_t*)crcState = crc;
}
#  define _FNPROCESS_FULLBLOCK(crcState, md5State, blockData, fileData) \
	md5crc_update_block_x2_arm_fused(crcState, md5State, blockData, fileData)
# endif
# include "md5x2-scalar.h"
# include "md5-scalar.h"
# include "hasher_input_base.h"
# include "hasher_md5crc_base.h"
#else
# include "hasher_input_stub.h"
# include "hasher_md5crc_stub.h"
#endif
