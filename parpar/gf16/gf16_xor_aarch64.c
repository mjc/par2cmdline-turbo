#include "gf16_xor.h"
#include "gf16_global.h"
#include "gf16_muladd_multi.h"
#include "gf16_neon_common.h"
#include <stdbool.h>
#include "../src/cpuid.h"

#include <stdlib.h>
#include <string.h>
#include <limits.h>

#if defined(__aarch64__)
# if defined(__APPLE__)
#  include <pthread.h>
#  include <sys/mman.h>
#  include <unistd.h>
#  include <libkern/OSCacheControl.h>
# elif !defined(_WIN32)
#  include <sys/mman.h>
#  include <unistd.h>
# endif
#endif

int gf16_xor_available_aarch64 = 0;

#if defined(__aarch64__)

static int gf16_xor_aarch64_has_sha3 = 0;
static uint64_t gf16_xor_aarch64_jit_single_calls = 0;
static uint64_t gf16_xor_aarch64_jit_multi_calls = 0;

#define GF16_XOR_AARCH64_WORDS 128
#define GF16_XOR_AARCH64_RET 0xD65F03C0u
#define GF16_XOR_AARCH64_SAVE_RESTORE_WORDS 18
#define GF16_XOR_AARCH64_MULTI_REGIONS 8
#define GF16_XOR_AARCH64_PACKED_INTERLEAVE 18
#define GF16_XOR_AARCH64_MODE_SET 1
#define GF16_XOR_AARCH64_MODE_APPLY 2

struct gf16_xor_aarch64_scratch {
	uint16_t polynomial;
	int jitOptStrat;
	uint16_t nibbleDeps[4][16][GF16_XOR_AARCH64_LANES];
};

struct gf16_xor_aarch64_mutscratch {
	uint16_t singleCoefficient;
	uint8_t singleMode;
	uint8_t singleValid;
	uint8_t multiValid;
	uint8_t multiSrcCount;
	uint8_t multiMode;
	unsigned multiSrcScale;
	void* jitPage;
	size_t jitLen;
	uint16_t multiCoefficients[GF16_XOR_AARCH64_MULTI_REGIONS];
};

typedef struct {
	uint64_t lo;
	uint64_t hi;
} gf16_xor_aarch64_vec;

#if defined(__GNUC__)
static __thread void* gf16_xor_aarch64_tls_mutScratch = NULL;
#else
static void* gf16_xor_aarch64_tls_mutScratch = NULL;
#endif

static HEDLEY_ALWAYS_INLINE size_t gf16_xor_aarch64_jit_pagesize(void) {
#if defined(__APPLE__) || !defined(_WIN32)
	long pageSize = sysconf(_SC_PAGESIZE);
	return pageSize > 0 ? (size_t)pageSize : (size_t)16384;
#else
	return (size_t)16384;
#endif
}

static HEDLEY_ALWAYS_INLINE void* gf16_xor_aarch64_jit_alloc_page(size_t* len) {
	size_t pageLen = gf16_xor_aarch64_jit_pagesize();
#if defined(__APPLE__)
	void* mem = mmap(NULL, pageLen, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE |
# ifdef MAP_ANONYMOUS
		MAP_ANONYMOUS |
# else
		MAP_ANON |
# endif
		MAP_JIT, -1, 0);
	if(mem == MAP_FAILED)
		return NULL;
	*len = pageLen;
	return mem;
#elif !defined(_WIN32)
	void* mem = mmap(NULL, pageLen, PROT_READ | PROT_WRITE, MAP_PRIVATE |
# ifdef MAP_ANONYMOUS
		MAP_ANONYMOUS,
# else
		MAP_ANON,
# endif
		-1, 0);
	if(mem == MAP_FAILED)
		return NULL;
	*len = pageLen;
	return mem;
#else
	UNUSED(len);
	return NULL;
#endif
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_jit_free_page(void* page, size_t len) {
#if defined(__APPLE__) || !defined(_WIN32)
	if(page)
		munmap(page, len);
#else
	UNUSED(page); UNUSED(len);
#endif
}

#if defined(__APPLE__)
struct gf16_xor_aarch64_jit_write_ctx {
	void* dst;
	const void* src;
	size_t len;
};

#if defined(PTHREAD_JIT_WRITE_ALLOW_CALLBACKS_NP)
static int gf16_xor_aarch64_jit_write_callback(void* ctxPtr) {
	const struct gf16_xor_aarch64_jit_write_ctx* ctx = (const struct gf16_xor_aarch64_jit_write_ctx*)ctxPtr;
	memcpy(ctx->dst, ctx->src, ctx->len);
	return 0;
}
PTHREAD_JIT_WRITE_ALLOW_CALLBACKS_NP(gf16_xor_aarch64_jit_write_callback);
#endif

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_jit_write_begin(void* page, size_t len) {
	UNUSED(page); UNUSED(len);
# if defined(__has_builtin)
#  if __has_builtin(__builtin_available)
	if(__builtin_available(macOS 11.0, *)) {
		if(pthread_jit_write_protect_supported_np())
			pthread_jit_write_protect_np(0);
	}
#  endif
# else
	if(pthread_jit_write_protect_supported_np())
		pthread_jit_write_protect_np(0);
# endif
	return 1;
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_jit_write_end(void* page, size_t len) {
# if defined(__has_builtin)
#  if __has_builtin(__builtin_available)
	if(__builtin_available(macOS 11.0, *)) {
		if(pthread_jit_write_protect_supported_np())
			pthread_jit_write_protect_np(1);
	}
#  endif
# else
	if(pthread_jit_write_protect_supported_np())
		pthread_jit_write_protect_np(1);
# endif
	sys_icache_invalidate(page, len);
	return 1;
}
#else
static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_jit_flush(void* page, size_t len) {
# if defined(__GNUC__) || defined(__clang__)
	__builtin___clear_cache((char*)page, (char*)page + len);
# else
	UNUSED(page); UNUSED(len);
# endif
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_jit_write_begin(void* page, size_t len) {
# if !defined(_WIN32)
	return mprotect(page, len, PROT_READ | PROT_WRITE) == 0;
# else
	UNUSED(page); UNUSED(len);
	return 0;
# endif
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_jit_write_end(void* page, size_t len) {
# if !defined(_WIN32)
	if(mprotect(page, len, PROT_READ | PROT_EXEC) != 0)
		return 0;
	gf16_xor_aarch64_jit_flush(page, len);
	return 1;
# else
	UNUSED(page); UNUSED(len);
	return 0;
# endif
}
#endif

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_jit_copy(void* page, const void* src, size_t len) {
#if defined(PTHREAD_JIT_WRITE_ALLOW_CALLBACKS_NP)
# if defined(__has_builtin)
#  if __has_builtin(__builtin_available)
	if(__builtin_available(macOS 11.4, *)) {
		struct gf16_xor_aarch64_jit_write_ctx ctx;
		ctx.dst = page;
		ctx.src = src;
		ctx.len = len;
		if(pthread_jit_write_with_callback_np(gf16_xor_aarch64_jit_write_callback, &ctx) != 0)
			return 0;
		sys_icache_invalidate(page, len);
		return 1;
	}
#  endif
# endif
#endif
	if(!gf16_xor_aarch64_jit_write_begin(page, len))
		return 0;
	memcpy(page, src, len);
	return gf16_xor_aarch64_jit_write_end(page, len);
}

static int gf16_xor_aarch64_jit_probe(void) {
	typedef void(*gf16_xor_aarch64_jit_probe_fn)(void);
	size_t len = 0;
	void* page = gf16_xor_aarch64_jit_alloc_page(&len);
	if(!page)
		return 0;
	uint32_t retInstr = GF16_XOR_AARCH64_RET;
	if(!gf16_xor_aarch64_jit_copy(page, &retInstr, sizeof(retInstr))) {
		gf16_xor_aarch64_jit_free_page(page, len);
		return 0;
	}
	((gf16_xor_aarch64_jit_probe_fn)page)();
	gf16_xor_aarch64_jit_free_page(page, len);
	return 1;
}

__attribute__((constructor))
static void gf16_xor_aarch64_probe_ctor(void) {
	gf16_xor_available_aarch64 = gf16_xor_aarch64_jit_probe();
	// Diagnostic toggle for comparing baseline NEON XOR lowering against EOR3 lowering.
	gf16_xor_aarch64_has_sha3 = CPU_HAS_NEON_SHA3 && !getenv("GF16_XOR_AARCH64_NO_EOR3");
}

void gf16_xor_aarch64_calc_masks(uint16_t coefficient, uint16_t masks[GF16_XOR_AARCH64_LANES]) {
	for(int i=0; i<GF16_XOR_AARCH64_LANES; i++)
		masks[i] = 0;
	
	uint16_t col = coefficient;
	for(int inBit=0; inBit<16; inBit++) {
		unsigned srcLane = 15 - inBit;
		for(int outBit=0; outBit<16; outBit++) {
			if(col & (1u << outBit))
				masks[15 - outBit] |= (uint16_t)(1u << srcLane);
		}
		col = GF16_MULTBY_TWO(col);
	}
}

void gf16_xor_aarch64_build_masks(uint16_t coefficient, uint16_t masks[GF16_XOR_AARCH64_LANES]) {
	gf16_xor_aarch64_calc_masks(coefficient, masks);
}

void gf16_xor_aarch64_reset_jit_stats(void) {
	gf16_xor_aarch64_jit_single_calls = 0;
	gf16_xor_aarch64_jit_multi_calls = 0;
}

void gf16_xor_aarch64_get_jit_stats(uint64_t *singleCalls, uint64_t *multiCalls) {
	if(singleCalls)
		*singleCalls = gf16_xor_aarch64_jit_single_calls;
	if(multiCalls)
		*multiCalls = gf16_xor_aarch64_jit_multi_calls;
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_build_masks_with_scratch(
	const struct gf16_xor_aarch64_scratch* scratch, uint16_t coefficient, uint16_t masks[GF16_XOR_AARCH64_LANES]
) {
	if(!scratch) {
		gf16_xor_aarch64_calc_masks(coefficient, masks);
		return;
	}
	memcpy(masks, scratch->nibbleDeps[0][coefficient & 0xfu], sizeof(uint16_t) * GF16_XOR_AARCH64_LANES);
	for(unsigned nibble=1; nibble<4; nibble++) {
		const uint16_t* dep = scratch->nibbleDeps[nibble][(coefficient >> (nibble*4)) & 0xfu];
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			masks[lane] ^= dep[lane];
	}
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_add_imm(unsigned rd, unsigned rn, unsigned imm12) {
	return 0x91000000u | ((imm12 & 0xfffu) << 10) | ((rn & 31u) << 5) | (rd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_sub_imm(unsigned rd, unsigned rn, unsigned imm12) {
	return 0xD1000000u | ((imm12 & 0xfffu) << 10) | ((rn & 31u) << 5) | (rd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_subs_imm(unsigned rd, unsigned rn, unsigned imm12) {
	return 0xF1000000u | ((imm12 & 0xfffu) << 10) | ((rn & 31u) << 5) | (rd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_ldr64(unsigned rt, unsigned rn, unsigned offsetBytes) {
	return 0xF9400000u | (((offsetBytes >> 3) & 0xfffu) << 10) | ((rn & 31u) << 5) | (rt & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_ldpq(unsigned vt, unsigned vt2, unsigned rn, unsigned offsetBytes) {
	return 0xAD400000u | (((offsetBytes >> 4) & 0x7fu) << 15) | ((vt2 & 31u) << 10) | ((rn & 31u) << 5) | (vt & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_stpq(unsigned vt, unsigned vt2, unsigned rn, unsigned offsetBytes) {
	return 0xAD000000u | (((offsetBytes >> 4) & 0x7fu) << 15) | ((vt2 & 31u) << 10) | ((rn & 31u) << 5) | (vt & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_eor16b(unsigned vd, unsigned vn, unsigned vm) {
	return 0x6E201C00u | ((vm & 31u) << 16) | ((vn & 31u) << 5) | (vd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_eor3_16b(unsigned vd, unsigned vn, unsigned vm, unsigned va) {
	return 0xCE000000u | ((va & 31u) << 10) | ((vm & 31u) << 16) | ((vn & 31u) << 5) | (vd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_mov16b(unsigned vd, unsigned vn) {
	return 0x4EA01C00u | ((vn & 31u) << 16) | ((vn & 31u) << 5) | (vd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_b_cond(int32_t wordOffset, unsigned cond) {
	return 0x54000000u | ((((uint32_t)wordOffset) & 0x7ffffu) << 5) | (cond & 0xfu);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_save_preserved(uint32_t** code) {
	write32((*code)++, gf16_xor_aarch64_emit_sub_imm(31, 31, 128));
	for(unsigned lane=8; lane<16; lane += 2)
		write32((*code)++, gf16_xor_aarch64_emit_stpq(lane, lane+1, 31, (lane - 8) * GF16_XOR_AARCH64_WIDTH));
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_restore_preserved(uint32_t** code) {
	for(unsigned lane=8; lane<16; lane += 2)
		write32((*code)++, gf16_xor_aarch64_emit_ldpq(lane, lane+1, 31, (lane - 8) * GF16_XOR_AARCH64_WIDTH));
	write32((*code)++, gf16_xor_aarch64_emit_add_imm(31, 31, 128));
}

typedef void (*gf16_xor_aarch64_jit_multi_fn)(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT srcPtrs, size_t len);
typedef void (*gf16_xor_aarch64_jit_single_fn)(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len);

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_multi_key_eq(
	unsigned storedSrcCount, unsigned storedSrcScale, uint8_t storedMode, const uint16_t* storedCoefficients,
	unsigned srcCount, const uint16_t* coefficients, unsigned srcScale, uint8_t mode
) {
	if(storedSrcCount != srcCount || storedSrcScale != srcScale || storedMode != mode)
		return 0;
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		if(storedCoefficients[srcIndex] != coefficients[srcIndex])
			return 0;
	}
	return 1;
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_multi_key_matches(
	const struct gf16_xor_aarch64_mutscratch* cache, unsigned srcCount,
	const uint16_t* coefficients, unsigned srcScale, uint8_t mode
) {
	if(!cache->multiValid)
		return 0;
	return gf16_xor_aarch64_multi_key_eq(cache->multiSrcCount, cache->multiSrcScale, cache->multiMode, cache->multiCoefficients, srcCount, coefficients, srcScale, mode);
}


static HEDLEY_ALWAYS_INLINE gf16_xor_aarch64_vec gf16_xor_aarch64_load_lane(const uint8_t* src, uint8_t lane) {
	gf16_xor_aarch64_vec value;
	value.lo = read64(src + lane*GF16_XOR_AARCH64_WIDTH);
	value.hi = read64(src + lane*GF16_XOR_AARCH64_WIDTH + 8);
	return value;
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_store_regs(
	uint8_t* dst, const gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES]
) {
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++) {
		write64(dst + lane*GF16_XOR_AARCH64_WIDTH, regs[lane].lo);
		write64(dst + lane*GF16_XOR_AARCH64_WIDTH + 8, regs[lane].hi);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_apply_mask_to_reg(
	gf16_xor_aarch64_vec* dst, uint16_t mask, const uint8_t* src
) {
	while(mask) {
		uint8_t lane = (uint8_t)__builtin_ctz(mask);
		gf16_xor_aarch64_vec srcLane = gf16_xor_aarch64_load_lane(src, lane);
		dst->lo ^= srcLane.lo;
		dst->hi ^= srcLane.hi;
		mask &= (uint16_t)(mask - 1);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_execute_masks(
	const uint16_t masks[GF16_XOR_AARCH64_LANES], uint8_t* dst, const uint8_t* src, int apply
) {
	gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES];
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++) {
		if(apply)
			regs[lane] = gf16_xor_aarch64_load_lane(dst, lane);
		else
			regs[lane].lo = regs[lane].hi = 0;
		gf16_xor_aarch64_apply_mask_to_reg(&regs[lane], masks[lane], src);
	}
	gf16_xor_aarch64_store_regs(dst, regs);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_execute_masks_multi_apply(
	unsigned srcCount, const uint16_t masks[][GF16_XOR_AARCH64_LANES], uint8_t* dst, const uint8_t* const* srcList
) {
	gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES];
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		regs[lane] = gf16_xor_aarch64_load_lane(dst, lane);
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			gf16_xor_aarch64_apply_mask_to_reg(&regs[lane], masks[srcIndex][lane], srcList[srcIndex]);
	}
	gf16_xor_aarch64_store_regs(dst, regs);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_execute_masks_multi_set(
	unsigned srcCount, const uint16_t masks[][GF16_XOR_AARCH64_LANES], uint8_t* dst, const uint8_t* const* srcList
) {
	gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES];
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		regs[lane].lo = regs[lane].hi = 0;
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			gf16_xor_aarch64_apply_mask_to_reg(&regs[lane], masks[srcIndex][lane], srcList[srcIndex]);
	}
	gf16_xor_aarch64_store_regs(dst, regs);
}

static HEDLEY_ALWAYS_INLINE uint64_t gf16_xor_aarch64_transpose8x8(uint64_t values) {
	values = (values & UINT64_C(0xAA55AA55AA55AA55))
		| ((values & UINT64_C(0x00AA00AA00AA00AA)) << 7)
		| ((values >> 7) & UINT64_C(0x00AA00AA00AA00AA));
	values = (values & UINT64_C(0xCCCC3333CCCC3333))
		| ((values & UINT64_C(0x0000CCCC0000CCCC)) << 14)
		| ((values >> 14) & UINT64_C(0x0000CCCC0000CCCC));
	values = (values & UINT64_C(0xF0F0F0F00F0F0F0F))
		| ((values & UINT64_C(0x00000000F0F0F0F0)) << 28)
		| ((values >> 28) & UINT64_C(0x00000000F0F0F0F0));
	return values;
}

static HEDLEY_ALWAYS_INLINE uint16x8_t gf16_xor_aarch64_pack_byte_bitmasks(uint8x16_t bytes) {
	uint64x2_t halves = vreinterpretq_u64_u8(bytes);
	uint8x8_t lo = vrev64_u8(vreinterpret_u8_u64(vcreate_u64(gf16_xor_aarch64_transpose8x8(vgetq_lane_u64(halves, 0)))));
	uint8x8_t hi = vrev64_u8(vreinterpret_u8_u64(vcreate_u64(gf16_xor_aarch64_transpose8x8(vgetq_lane_u64(halves, 1)))));
	return vorrq_u16(vmovl_u8(lo), vshlq_n_u16(vmovl_u8(hi), 8));
}

static HEDLEY_ALWAYS_INLINE uint64x2x2_t gf16_xor_aarch64_trnq_u64(uint64x2_t a, uint64x2_t b) {
	uint64x2x2_t result;
	result.val[0] = vcombine_u64(vget_low_u64(a), vget_low_u64(b));
	result.val[1] = vcombine_u64(vget_high_u64(a), vget_high_u64(b));
	return result;
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_transpose8x8_u16(uint16x8_t rows[8]) {
	uint16x8x2_t stage0_01 = vtrnq_u16(rows[0], rows[1]);
	uint16x8x2_t stage0_23 = vtrnq_u16(rows[2], rows[3]);
	uint16x8x2_t stage0_45 = vtrnq_u16(rows[4], rows[5]);
	uint16x8x2_t stage0_67 = vtrnq_u16(rows[6], rows[7]);
	uint32x4x2_t stage1_0123_even = vtrnq_u32(vreinterpretq_u32_u16(stage0_01.val[0]), vreinterpretq_u32_u16(stage0_23.val[0]));
	uint32x4x2_t stage1_0123_odd = vtrnq_u32(vreinterpretq_u32_u16(stage0_01.val[1]), vreinterpretq_u32_u16(stage0_23.val[1]));
	uint32x4x2_t stage1_4567_even = vtrnq_u32(vreinterpretq_u32_u16(stage0_45.val[0]), vreinterpretq_u32_u16(stage0_67.val[0]));
	uint32x4x2_t stage1_4567_odd = vtrnq_u32(vreinterpretq_u32_u16(stage0_45.val[1]), vreinterpretq_u32_u16(stage0_67.val[1]));
	uint64x2x2_t stage2_04 = gf16_xor_aarch64_trnq_u64(vreinterpretq_u64_u32(stage1_0123_even.val[0]), vreinterpretq_u64_u32(stage1_4567_even.val[0]));
	uint64x2x2_t stage2_26 = gf16_xor_aarch64_trnq_u64(vreinterpretq_u64_u32(stage1_0123_even.val[1]), vreinterpretq_u64_u32(stage1_4567_even.val[1]));
	uint64x2x2_t stage2_15 = gf16_xor_aarch64_trnq_u64(vreinterpretq_u64_u32(stage1_0123_odd.val[0]), vreinterpretq_u64_u32(stage1_4567_odd.val[0]));
	uint64x2x2_t stage2_37 = gf16_xor_aarch64_trnq_u64(vreinterpretq_u64_u32(stage1_0123_odd.val[1]), vreinterpretq_u64_u32(stage1_4567_odd.val[1]));
	rows[0] = vreinterpretq_u16_u64(stage2_04.val[0]);
	rows[1] = vreinterpretq_u16_u64(stage2_15.val[0]);
	rows[2] = vreinterpretq_u16_u64(stage2_26.val[0]);
	rows[3] = vreinterpretq_u16_u64(stage2_37.val[0]);
	rows[4] = vreinterpretq_u16_u64(stage2_04.val[1]);
	rows[5] = vreinterpretq_u16_u64(stage2_15.val[1]);
	rows[6] = vreinterpretq_u16_u64(stage2_26.val[1]);
	rows[7] = vreinterpretq_u16_u64(stage2_37.val[1]);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_prepare_split(const uint8_t* in, uint8x16_t* lo, uint8x16_t* hi) {
	uint8x16x2_t bytes = vld2q_u8(in);
	*lo = bytes.val[0];
	*hi = bytes.val[1];
}

static HEDLEY_ALWAYS_INLINE uint8x16_t gf16_xor_aarch64_expand_bitmask(uint16_t mask, unsigned bit) {
	const uint16x8_t weightsLo = {1, 2, 4, 8, 16, 32, 64, 128};
	const uint16x8_t weightsHi = {256, 512, 1024, 2048, 4096, 8192, 16384, 32768};
	uint16x8_t maskVec = vdupq_n_u16(mask);
	uint16x8_t bitVec = vdupq_n_u16((uint16_t)(1u << bit));
	return vcombine_u8(
		vmovn_u16(vandq_u16(vtstq_u16(maskVec, weightsLo), bitVec)),
		vmovn_u16(vandq_u16(vtstq_u16(maskVec, weightsHi), bitVec))
	);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_add_transformed(
	uint8_t *HEDLEY_RESTRICT dstEnd, const uint8_t *HEDLEY_RESTRICT srcEnd, size_t len, unsigned srcScale
) {
	ASSUME((len & (sizeof(uint8x16_t)*2 - 1)) == 0);
	for(intptr_t ptr = -(intptr_t)len; ptr; ptr += sizeof(uint8x16_t)*2) {
		uint8x16x2_t dst = vld1q_u8_x2_align(dstEnd + ptr);
		uint8x16x2_t src = _vld1q_u8_x2(srcEnd + ptr*srcScale);
		dst.val[0] = veorq_u8(dst.val[0], src.val[0]);
		dst.val[1] = veorq_u8(dst.val[1], src.val[1]);
		vst1q_u8_x2_align(dstEnd + ptr, dst);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_run_set_blocks(
	void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, const uint16_t masks[GF16_XOR_AARCH64_LANES]
) {
	uint8_t* out = (uint8_t*)dst + len;
	const uint8_t* in = (const uint8_t*)src + len;
	if(dst == src) {
		uint8_t tmp[GF16_XOR_AARCH64_STRIDE];
		for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE) {
			gf16_xor_aarch64_execute_masks(masks, tmp, in + ptr, 0);
			memcpy(out + ptr, tmp, sizeof(tmp));
		}
	} else {
		for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE)
			gf16_xor_aarch64_execute_masks(masks, out + ptr, in + ptr, 0);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_run_apply_blocks(
	void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, const uint16_t masks[GF16_XOR_AARCH64_LANES]
) {
	uint8_t* out = (uint8_t*)dst + len;
	const uint8_t* in = (const uint8_t*)src + len;
	for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE)
		gf16_xor_aarch64_execute_masks(masks, out + ptr, in + ptr, 1);
}

static HEDLEY_ALWAYS_INLINE unsigned gf16_xor_aarch64_mask_emit_words(uint16_t mask, int apply) {
	unsigned count = (unsigned)__builtin_popcount(mask);
	if(!count)
		return 0;
	if(!gf16_xor_aarch64_has_sha3)
		return apply ? count : count;
	if(apply)
		return (count + 1) >> 1;
	if(count <= 2)
		return 1;
	count -= 3;
	return 1 + (count >> 1) + (count & 1);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_xor_mask(
	uint32_t** code, unsigned dst, uint16_t mask, int apply
) {
	if(!mask)
		return;
	uint8_t srcLanes[GF16_XOR_AARCH64_LANES];
	unsigned srcCount = 0;
	while(mask) {
		srcLanes[srcCount++] = (uint8_t)(16 + __builtin_ctz(mask));
		mask &= (uint16_t)(mask - 1);
	}
	if(apply) {
		if(gf16_xor_aarch64_has_sha3 && srcCount >= 2) {
			unsigned srcIndex = 0;
			for(; srcIndex+1<srcCount; srcIndex += 2)
				write32((*code)++, gf16_xor_aarch64_emit_eor3_16b(dst, dst, srcLanes[srcIndex], srcLanes[srcIndex+1]));
			if(srcIndex < srcCount)
				write32((*code)++, gf16_xor_aarch64_emit_eor16b(dst, dst, srcLanes[srcIndex]));
		} else {
			for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++)
				write32((*code)++, gf16_xor_aarch64_emit_eor16b(dst, dst, srcLanes[srcIndex]));
		}
		return;
	}
	if(srcCount == 1) {
		write32((*code)++, gf16_xor_aarch64_emit_mov16b(dst, srcLanes[0]));
	} else if(srcCount == 2) {
		write32((*code)++, gf16_xor_aarch64_emit_eor16b(dst, srcLanes[0], srcLanes[1]));
	} else if(gf16_xor_aarch64_has_sha3) {
		write32((*code)++, gf16_xor_aarch64_emit_eor3_16b(dst, srcLanes[0], srcLanes[1], srcLanes[2]));
		unsigned srcIndex = 3;
		for(; srcIndex+1<srcCount; srcIndex += 2)
			write32((*code)++, gf16_xor_aarch64_emit_eor3_16b(dst, dst, srcLanes[srcIndex], srcLanes[srcIndex+1]));
		if(srcIndex < srcCount)
			write32((*code)++, gf16_xor_aarch64_emit_eor16b(dst, dst, srcLanes[srcIndex]));
	} else {
		write32((*code)++, gf16_xor_aarch64_emit_eor16b(dst, srcLanes[0], srcLanes[1]));
		for(unsigned srcIndex=2; srcIndex<srcCount; srcIndex++)
			write32((*code)++, gf16_xor_aarch64_emit_eor16b(dst, dst, srcLanes[srcIndex]));
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_add_scaled_imm(uint32_t** code, unsigned rd, unsigned rn, unsigned value) {
	while(value > 4095) {
		write32((*code)++, gf16_xor_aarch64_emit_add_imm(rd, rn, 4095));
		rn = rd;
		value -= 4095;
	}
	if(value)
		write32((*code)++, gf16_xor_aarch64_emit_add_imm(rd, rn, value));
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_stride_scale(unsigned srcScale, unsigned* scaledStride) {
	if(srcScale > UINT_MAX / GF16_XOR_AARCH64_STRIDE)
		return 0;
	*scaledStride = GF16_XOR_AARCH64_STRIDE * srcScale;
	return 1;
}

static HEDLEY_ALWAYS_INLINE unsigned gf16_xor_aarch64_multi_src_reg(unsigned srcIndex) {
	ASSUME(srcIndex < GF16_XOR_AARCH64_MULTI_REGIONS);
	return 9 + srcIndex;
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_write_jit(
	const struct gf16_xor_aarch64_scratch* scratch, struct gf16_xor_aarch64_mutscratch* cache, uint16_t coefficient, uint8_t mode
) {
	if(!cache->jitPage)
		return;
	if(cache->singleValid && cache->singleCoefficient == coefficient && cache->singleMode == mode)
		return;
	uint16_t masks[GF16_XOR_AARCH64_LANES];
	gf16_xor_aarch64_build_masks_with_scratch(scratch, coefficient, masks);
	size_t words = GF16_XOR_AARCH64_SAVE_RESTORE_WORDS + 16 + 16 + 16 + 4 + 1;
	if(mode == GF16_XOR_AARCH64_MODE_APPLY)
		words += 16;
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		words += gf16_xor_aarch64_mask_emit_words(masks[lane], mode == GF16_XOR_AARCH64_MODE_APPLY);
	if(words * sizeof(uint32_t) > cache->jitLen) {
		cache->singleValid = 0;
		cache->multiValid = 0;
		return;
	}
	uint32_t codeBuf[words];
	uint32_t* code = codeBuf;
	gf16_xor_aarch64_emit_save_preserved(&code);
	uint32_t* loop = code;
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane += 2)
		write32(code++, gf16_xor_aarch64_emit_ldpq(16 + lane, 16 + lane + 1, 1, lane*GF16_XOR_AARCH64_WIDTH));
	if(mode == GF16_XOR_AARCH64_MODE_APPLY) {
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane += 2)
			write32(code++, gf16_xor_aarch64_emit_ldpq(lane, lane+1, 0, lane*GF16_XOR_AARCH64_WIDTH));
	} else {
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			write32(code++, gf16_xor_aarch64_emit_eor16b(lane, lane, lane));
	}
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		gf16_xor_aarch64_emit_xor_mask(&code, lane, masks[lane], mode == GF16_XOR_AARCH64_MODE_APPLY);
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane += 2)
		write32(code++, gf16_xor_aarch64_emit_stpq(lane, lane+1, 0, lane*GF16_XOR_AARCH64_WIDTH));
	write32(code++, gf16_xor_aarch64_emit_add_imm(0, 0, GF16_XOR_AARCH64_STRIDE));
	write32(code++, gf16_xor_aarch64_emit_add_imm(1, 1, GF16_XOR_AARCH64_STRIDE));
	write32(code++, gf16_xor_aarch64_emit_subs_imm(2, 2, GF16_XOR_AARCH64_STRIDE));
	int32_t branchOffset = (int32_t)(loop - code);
	write32(code++, gf16_xor_aarch64_emit_b_cond(branchOffset, 1));
	gf16_xor_aarch64_emit_restore_preserved(&code);
	write32(code++, GF16_XOR_AARCH64_RET);
	size_t codeBytes = (size_t)((uint8_t*)code - (uint8_t*)codeBuf);
	ASSUME(codeBytes <= words * sizeof(uint32_t));
	ASSUME(codeBytes <= cache->jitLen);
	if(!gf16_xor_aarch64_jit_copy(cache->jitPage, codeBuf, codeBytes)) {
		cache->singleValid = 0;
		cache->multiValid = 0;
		return;
	}
	cache->singleCoefficient = coefficient;
	cache->singleMode = mode;
	cache->singleValid = 1;
	cache->multiValid = 0;
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_write_multi_jit(
	const struct gf16_xor_aarch64_scratch* scratch, struct gf16_xor_aarch64_mutscratch* cache,
	unsigned srcCount, const uint16_t* coefficients, unsigned srcScale, uint8_t mode
) {
	if(!cache->jitPage)
		return 0;
	ASSUME(srcCount <= GF16_XOR_AARCH64_MULTI_REGIONS);
	if(srcCount > GF16_XOR_AARCH64_MULTI_REGIONS)
		return 0;
	if(gf16_xor_aarch64_multi_key_matches(cache, srcCount, coefficients, srcScale, mode))
		return 1;
	uint16_t masks[GF16_XOR_AARCH64_MULTI_REGIONS][GF16_XOR_AARCH64_LANES];
	unsigned scaledStride;
	if(!gf16_xor_aarch64_stride_scale(srcScale, &scaledStride))
		return 0;
	unsigned srcStepWords = (scaledStride + 4094) / 4095;
	size_t words = GF16_XOR_AARCH64_SAVE_RESTORE_WORDS + GF16_XOR_AARCH64_MULTI_REGIONS + 16 + 16 + 4 + 1;
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		gf16_xor_aarch64_build_masks_with_scratch(scratch, coefficients[srcIndex], masks[srcIndex]);
		words += 1 + GF16_XOR_AARCH64_LANES + srcStepWords;
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			words += gf16_xor_aarch64_mask_emit_words(masks[srcIndex][lane], 1);
	}
	if(words * sizeof(uint32_t) > cache->jitLen)
		return 0;
	uint32_t codeBuf[words];
	uint32_t* code = codeBuf;
	gf16_xor_aarch64_emit_save_preserved(&code);
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++)
		write32(code++, gf16_xor_aarch64_emit_ldr64(gf16_xor_aarch64_multi_src_reg(srcIndex), 1, srcIndex * sizeof(void*)));
	uint32_t* loop = code;
	if(mode == GF16_XOR_AARCH64_MODE_APPLY) {
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane += 2)
			write32(code++, gf16_xor_aarch64_emit_ldpq(lane, lane+1, 0, lane*GF16_XOR_AARCH64_WIDTH));
	} else {
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			write32(code++, gf16_xor_aarch64_emit_eor16b(lane, lane, lane));
	}
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		unsigned srcReg = gf16_xor_aarch64_multi_src_reg(srcIndex);
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane += 2)
			write32(code++, gf16_xor_aarch64_emit_ldpq(16 + lane, 16 + lane + 1, srcReg, lane * GF16_XOR_AARCH64_WIDTH));
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			gf16_xor_aarch64_emit_xor_mask(&code, lane, masks[srcIndex][lane], 1);
	}
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane += 2)
		write32(code++, gf16_xor_aarch64_emit_stpq(lane, lane+1, 0, lane*GF16_XOR_AARCH64_WIDTH));
	write32(code++, gf16_xor_aarch64_emit_add_imm(0, 0, GF16_XOR_AARCH64_STRIDE));
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		unsigned srcReg = gf16_xor_aarch64_multi_src_reg(srcIndex);
		gf16_xor_aarch64_emit_add_scaled_imm(&code, srcReg, srcReg, scaledStride);
	}
	write32(code++, gf16_xor_aarch64_emit_subs_imm(2, 2, GF16_XOR_AARCH64_STRIDE));
	int32_t branchOffset = (int32_t)(loop - code);
	write32(code++, gf16_xor_aarch64_emit_b_cond(branchOffset, 1));
	gf16_xor_aarch64_emit_restore_preserved(&code);
	write32(code++, GF16_XOR_AARCH64_RET);
	size_t codeBytes = (size_t)((uint8_t*)code - (uint8_t*)codeBuf);
	ASSUME(codeBytes <= words * sizeof(uint32_t));
	ASSUME(codeBytes <= cache->jitLen);
	if(!gf16_xor_aarch64_jit_copy(cache->jitPage, codeBuf, codeBytes)) {
		cache->singleValid = 0;
		cache->multiValid = 0;
		return 0;
	}
	cache->singleValid = 0;
	cache->multiValid = 1;
	cache->multiSrcCount = (uint8_t)srcCount;
	cache->multiMode = mode;
	cache->multiSrcScale = srcScale;
	memcpy(cache->multiCoefficients, coefficients, srcCount * sizeof(uint16_t));
	return 1;
}

HEDLEY_DIAGNOSTIC_PUSH
HEDLEY_DIAGNOSTIC_DISABLE_UNUSED_FUNCTION
static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_finish_block_scalar(void *HEDLEY_RESTRICT dst) {
	const uint16_t* in = (const uint16_t*)dst;
	uint16_t words[GF16_XOR_AARCH64_WORDS];
	for(unsigned group=0; group<8; group++) {
		for(unsigned word=0; word<16; word++) {
			uint16_t bitMask = (uint16_t)(1u << word);
			uint16_t value = 0;
			for(unsigned lane=0; lane<8; lane++) {
				value <<= 1;
				value |= !!(in[lane*8 + group] & bitMask);
			}
			for(unsigned lane=0; lane<8; lane++) {
				value <<= 1;
				value |= !!(in[64 + lane*8 + group] & bitMask);
			}
			words[group*16 + word] = value;
		}
	}
	memcpy(dst, words, sizeof(words));
}
HEDLEY_DIAGNOSTIC_POP

static HEDLEY_ALWAYS_INLINE void gf16_xor_prepare_block_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	uint16_t* out = (uint16_t*)dst;
	const uint8_t* in = (const uint8_t*)src;
	uint16x8_t hiRows[8];
	uint16x8_t loRows[8];
	for(unsigned group=0; group<8; group++) {
		uint8x16_t lo, hi;
		gf16_xor_aarch64_prepare_split(in + group * 32, &lo, &hi);
		hiRows[group] = gf16_xor_aarch64_pack_byte_bitmasks(hi);
		loRows[group] = gf16_xor_aarch64_pack_byte_bitmasks(lo);
	}
	gf16_xor_aarch64_transpose8x8_u16(hiRows);
	gf16_xor_aarch64_transpose8x8_u16(loRows);
	for(unsigned row=0; row<8; row++) {
		vst1q_u16(out + row*8, hiRows[row]);
		vst1q_u16(out + 64 + row*8, loRows[row]);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_prepare_block_insitu_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	uint16_t* out = (uint16_t*)dst;
	const uint8_t* in = (const uint8_t*)src;
	uint16x8_t hiRows[8];
	uint16x8_t loRows[8];
	for(unsigned group=0; group<8; group++) {
		uint8x16_t lo, hi;
		gf16_xor_aarch64_prepare_split(in + group * 32, &lo, &hi);
		hiRows[group] = gf16_xor_aarch64_pack_byte_bitmasks(hi);
		loRows[group] = gf16_xor_aarch64_pack_byte_bitmasks(lo);
	}
	gf16_xor_aarch64_transpose8x8_u16(hiRows);
	gf16_xor_aarch64_transpose8x8_u16(loRows);
	for(unsigned row=0; row<8; row++) {
		vst1q_u16(out + row*8, hiRows[row]);
		vst1q_u16(out + 64 + row*8, loRows[row]);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_prepare_blocku_aarch64(void* dst, const void* src, size_t remaining) {
	uint8_t tmp[GF16_XOR_AARCH64_STRIDE] = {0};
	memcpy(tmp, src, remaining);
	gf16_xor_prepare_block_aarch64(dst, tmp);
}

void gf16_xor_finish_block_aarch64(void *HEDLEY_RESTRICT dst);

static HEDLEY_ALWAYS_INLINE void gf16_xor_finish_copy_block_neon_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	const uint16_t* in = (const uint16_t*)src;
	uint8_t* out = (uint8_t*)dst;
	for(unsigned group=0; group<8; group++) {
		uint8x16_t lo = vdupq_n_u8(0);
		uint8x16_t hi = vdupq_n_u8(0);
		for(unsigned lane=0; lane<8; lane++) {
			hi = vorrq_u8(hi, gf16_xor_aarch64_expand_bitmask(in[lane*8 + group], 7 - lane));
			lo = vorrq_u8(lo, gf16_xor_aarch64_expand_bitmask(in[(8 + lane)*8 + group], 7 - lane));
		}
		uint8x16x2_t bytes;
		bytes.val[0] = lo;
		bytes.val[1] = hi;
		vst2q_u8(out + group * 32, bytes);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_checksum_prepare_aarch64(
	void *HEDLEY_RESTRICT dst, void *HEDLEY_RESTRICT checksum, const size_t blockLen, gf16_transform_block_rst prepareBlock
) {
	ASSUME(blockLen == GF16_XOR_AARCH64_STRIDE);
	ALIGN_TO(16, uint8_t tmp[GF16_XOR_AARCH64_STRIDE]) = {0};
	vst1q_u8(tmp, gf16_checksum_load(checksum));
	prepareBlock(dst, tmp);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_checksum_decode_aarch64(void *HEDLEY_RESTRICT checksum, const void *HEDLEY_RESTRICT src) {
	ALIGN_TO(16, uint8_t tmp[GF16_XOR_AARCH64_STRIDE]);
	memcpy(tmp, src, sizeof(tmp));
	gf16_xor_finish_block_aarch64(tmp);
	memcpy(checksum, tmp, sizeof(uint8x16_t));
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_checksum_encode_aarch64(void *HEDLEY_RESTRICT dst, void *HEDLEY_RESTRICT checksum) {
	gf16_xor_checksum_prepare_aarch64(dst, checksum, GF16_XOR_AARCH64_STRIDE, gf16_xor_prepare_block_aarch64);
}

void gf16_xor_finish_block_aarch64(void *HEDLEY_RESTRICT dst) {
	uint8_t tmp[GF16_XOR_AARCH64_STRIDE];
	gf16_xor_finish_copy_block_neon_aarch64(tmp, dst);
	memcpy(dst, tmp, sizeof(tmp));
}

void gf16_xor_finish_copy_block_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	gf16_xor_finish_copy_block_neon_aarch64(dst, src);
}

void gf16_xor_finish_copy_blocku_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t bytes) {
	uint8_t block[GF16_XOR_AARCH64_STRIDE];
	gf16_xor_finish_copy_block_aarch64(block, src);
	memcpy(dst, block, bytes);
}

#ifdef PARPAR_INVERT_SUPPORT
void gf16_xor_prepare_aarch64(void* dst, const void* src, size_t srcLen) {
	if(dst == src) {
		ASSUME(srcLen % GF16_XOR_AARCH64_STRIDE == 0);
		gf16_prepare(dst, src, srcLen, GF16_XOR_AARCH64_STRIDE, &gf16_xor_prepare_block_insitu_aarch64, &gf16_xor_prepare_blocku_aarch64);
	} else {
		gf16_prepare(dst, src, srcLen, GF16_XOR_AARCH64_STRIDE, &gf16_xor_prepare_block_aarch64, &gf16_xor_prepare_blocku_aarch64);
	}
}

void gf16_xor_finish_aarch64(void *HEDLEY_RESTRICT dst, size_t len) {
	gf16_finish(dst, len, GF16_XOR_AARCH64_STRIDE, &gf16_xor_finish_block_aarch64);
}
#endif

static HEDLEY_ALWAYS_INLINE uint16_t gf16_xor_aarch64_replace_word(void* data, size_t index, uint16_t newValue) {
	uint16_t* base = (uint16_t*)data;
	unsigned group = (unsigned)(index >> 4);
	uint16_t wordMask = (uint16_t)(1u << (index & 15));
	uint16_t oldValue = 0;
	for(unsigned lane=0; lane<8; lane++) {
		uint16_t word = base[lane*8 + group];
		oldValue <<= 1;
		oldValue |= !!(word & wordMask);
		if(newValue & (uint16_t)(1u << (15 - lane)))
			base[lane*8 + group] = word | wordMask;
		else
			base[lane*8 + group] = word & (uint16_t)~wordMask;
	}
	for(unsigned lane=0; lane<8; lane++) {
		uint16_t word = base[64 + lane*8 + group];
		oldValue <<= 1;
		oldValue |= !!(word & wordMask);
		if(newValue & (uint16_t)(1u << (7 - lane)))
			base[64 + lane*8 + group] = word | wordMask;
		else
			base[64 + lane*8 + group] = word & (uint16_t)~wordMask;
	}
	return oldValue;
}

#ifdef PARPAR_INVERT_SUPPORT
uint16_t gf16_xor16_replace_word_aarch64(void* data, size_t index, uint16_t newValue) {
	return gf16_xor_aarch64_replace_word(data, index, newValue);
}
#endif

static HEDLEY_ALWAYS_INLINE void gf16_xor_muladd_x_aarch64(
	const void *HEDLEY_RESTRICT scratch, uint8_t *HEDLEY_RESTRICT _dst, const unsigned srcScale,
	GF16_MULADD_MULTI_SRCLIST, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients,
	const int doPrefetch, const char* _pf
) {
	const struct gf16_xor_aarch64_scratch* depScratch = (const struct gf16_xor_aarch64_scratch*)scratch;
	GF16_MULADD_MULTI_SRC_UNUSED(18);
	const uint8_t* srcList[18] = {
		_src1, _src2, _src3, _src4, _src5, _src6, _src7, _src8, _src9,
		_src10, _src11, _src12, _src13, _src14, _src15, _src16, _src17, _src18
	};
	
	if(doPrefetch && _pf)
		__builtin_prefetch(_pf, 1, 2);

	unsigned addIndices[18];
	unsigned addCount = 0;
	uint16_t activeCoefficients[18];
	unsigned activeIndices[18];
	unsigned activeCount = 0;
	unsigned fallbackStart = 0;
	for(int srcIndex=0; srcIndex<srcCount; srcIndex++) {
		if(!coefficients[srcIndex])
			continue;
		if(srcScale == 1 && coefficients[srcIndex] == 1) {
			addIndices[addCount++] = (unsigned)srcIndex;
			continue;
		}
		activeCoefficients[activeCount] = coefficients[srcIndex];
		activeIndices[activeCount] = (unsigned)srcIndex;
		activeCount++;
	}

	if(addCount && activeCount) {
		for(unsigned addIndex=0; addIndex<addCount; addIndex++) {
			activeCoefficients[activeCount] = 1;
			activeIndices[activeCount] = addIndices[addIndex];
			activeCount++;
		}
		addCount = 0;
	}

	if(addCount) {
		for(unsigned addIndex=0; addIndex<addCount; addIndex++)
			gf16_xor_aarch64_add_transformed(_dst, srcList[addIndices[addIndex]], len, srcScale);
	}

	if(gf16_xor_aarch64_tls_mutScratch && activeCount) {
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)gf16_xor_aarch64_tls_mutScratch;
		if(cache->jitPage) {
			uint8_t* dstBase = _dst - len;
			unsigned activeIndex = 0;
			for(; activeIndex<activeCount; activeIndex += GF16_XOR_AARCH64_MULTI_REGIONS) {
				unsigned chunkCount = activeCount - activeIndex;
				if(chunkCount > GF16_XOR_AARCH64_MULTI_REGIONS)
					chunkCount = GF16_XOR_AARCH64_MULTI_REGIONS;
				if(!gf16_xor_aarch64_write_multi_jit(depScratch, cache, chunkCount, activeCoefficients + activeIndex, srcScale, GF16_XOR_AARCH64_MODE_APPLY))
					break;
				const uint8_t* baseSrcList[GF16_XOR_AARCH64_MULTI_REGIONS];
				for(unsigned chunkIndex=0; chunkIndex<chunkCount; chunkIndex++) {
					unsigned srcIndex = activeIndices[activeIndex + chunkIndex];
					baseSrcList[chunkIndex] = srcList[srcIndex] - len*srcScale;
				}
				gf16_xor_aarch64_jit_multi_calls++;
				((gf16_xor_aarch64_jit_multi_fn)cache->jitPage)(dstBase, baseSrcList, len);
			}
			if(activeIndex == activeCount) {
				cache->singleValid = 0;
				return;
			}
			fallbackStart = activeIndex;
		}
		if(srcScale == 1) {
			uint8_t* dstBase = _dst - len;
			for(unsigned srcIndex=fallbackStart; srcIndex<activeCount; srcIndex++) {
				gf16_xor_jit_muladd_aarch64(
					scratch,
					dstBase,
					srcList[activeIndices[srcIndex]] - len,
					len,
					activeCoefficients[srcIndex],
					gf16_xor_aarch64_tls_mutScratch
				);
			}
			return;
		}
	}

	uint16_t activeMasks[18][GF16_XOR_AARCH64_LANES];
	for(unsigned activeIndex=fallbackStart; activeIndex<activeCount; activeIndex++)
		gf16_xor_aarch64_build_masks_with_scratch(depScratch, activeCoefficients[activeIndex], activeMasks[activeIndex]);

	for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE) {
		uint8_t* dst = _dst + ptr;
		const uint8_t* blockSrcList[18];
		for(unsigned srcIndex=fallbackStart; srcIndex<activeCount; srcIndex++)
			blockSrcList[srcIndex] = srcList[activeIndices[srcIndex]] + ptr*srcScale;
		if(activeCount > fallbackStart)
			gf16_xor_aarch64_execute_masks_multi_apply(activeCount - fallbackStart, activeMasks + fallbackStart, dst, blockSrcList + fallbackStart);
		else {
			(void)scratch;
		}
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_muladd_setfirst_x_aarch64(
	const void *HEDLEY_RESTRICT scratch, uint8_t *HEDLEY_RESTRICT _dst, const unsigned srcScale,
	GF16_MULADD_MULTI_SRCLIST, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients,
	const int doPrefetch, const char* _pf
) {
	const struct gf16_xor_aarch64_scratch* depScratch = (const struct gf16_xor_aarch64_scratch*)scratch;
	GF16_MULADD_MULTI_SRC_UNUSED(18);
	const uint8_t* srcList[18] = {
		_src1, _src2, _src3, _src4, _src5, _src6, _src7, _src8, _src9,
		_src10, _src11, _src12, _src13, _src14, _src15, _src16, _src17, _src18
	};
	
	if(doPrefetch && _pf)
		__builtin_prefetch(_pf, 1, 2);
	
	uint16_t activeCoefficients[18];
	unsigned activeIndices[18];
	unsigned activeCount = 0;
	unsigned fallbackStart = 0;
	for(int srcIndex=0; srcIndex<srcCount; srcIndex++) {
		if(!coefficients[srcIndex])
			continue;
		activeCoefficients[activeCount] = coefficients[srcIndex];
		activeIndices[activeCount] = (unsigned)srcIndex;
		activeCount++;
	}
	
	if(!activeCount) {
		memset(_dst - len, 0, len);
		return;
	}
	
	if(gf16_xor_aarch64_tls_mutScratch && activeCount) {
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)gf16_xor_aarch64_tls_mutScratch;
		if(cache->jitPage) {
			uint8_t* dstBase = _dst - len;
			unsigned activeIndex = 0;
			for(; activeIndex<activeCount; activeIndex += GF16_XOR_AARCH64_MULTI_REGIONS) {
				unsigned chunkCount = activeCount - activeIndex;
				if(chunkCount > GF16_XOR_AARCH64_MULTI_REGIONS)
					chunkCount = GF16_XOR_AARCH64_MULTI_REGIONS;
				uint8_t chunkMode = activeIndex == 0 ? GF16_XOR_AARCH64_MODE_SET : GF16_XOR_AARCH64_MODE_APPLY;
				if(!gf16_xor_aarch64_write_multi_jit(depScratch, cache, chunkCount, activeCoefficients + activeIndex, srcScale, chunkMode))
					break;
				const uint8_t* baseSrcList[GF16_XOR_AARCH64_MULTI_REGIONS];
				for(unsigned chunkIndex=0; chunkIndex<chunkCount; chunkIndex++) {
					unsigned srcIndex = activeIndices[activeIndex + chunkIndex];
					baseSrcList[chunkIndex] = srcList[srcIndex] - len*srcScale;
				}
				gf16_xor_aarch64_jit_multi_calls++;
				((gf16_xor_aarch64_jit_multi_fn)cache->jitPage)(dstBase, baseSrcList, len);
			}
			if(activeIndex == activeCount) {
				cache->singleValid = 0;
				return;
			}
			fallbackStart = activeIndex;
		}
		if(srcScale == 1) {
			uint8_t* dstBase = _dst - len;
			unsigned activeIndex = fallbackStart;
			if(activeIndex == 0 && activeIndex < activeCount) {
				gf16_xor_jit_mul_aarch64(
					scratch,
					dstBase,
					srcList[activeIndices[activeIndex]] - len,
					len,
					activeCoefficients[activeIndex],
					gf16_xor_aarch64_tls_mutScratch
				);
				activeIndex++;
			}
			for(; activeIndex<activeCount; activeIndex++) {
				gf16_xor_jit_muladd_aarch64(
					scratch,
					dstBase,
					srcList[activeIndices[activeIndex]] - len,
					len,
					activeCoefficients[activeIndex],
					gf16_xor_aarch64_tls_mutScratch
				);
			}
			return;
		}
	}
	
	uint16_t activeMasks[18][GF16_XOR_AARCH64_LANES];
	for(unsigned activeIndex=fallbackStart; activeIndex<activeCount; activeIndex++)
		gf16_xor_aarch64_build_masks_with_scratch(depScratch, activeCoefficients[activeIndex], activeMasks[activeIndex]);
	
	for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE) {
		uint8_t* dst = _dst + ptr;
		const uint8_t* blockSrcList[18];
		for(unsigned srcIndex=fallbackStart; srcIndex<activeCount; srcIndex++)
			blockSrcList[srcIndex] = srcList[activeIndices[srcIndex]] + ptr*srcScale;
		if(activeCount > fallbackStart) {
			if(fallbackStart == 0)
				gf16_xor_aarch64_execute_masks_multi_set(activeCount - fallbackStart, activeMasks + fallbackStart, dst, blockSrcList + fallbackStart);
			else
				gf16_xor_aarch64_execute_masks_multi_apply(activeCount - fallbackStart, activeMasks + fallbackStart, dst, blockSrcList + fallbackStart);
		}
		else {
			(void)scratch;
		}
	}
}

#ifdef PARPAR_INVERT_SUPPORT
void gf16_xor_jit_mul_aarch64(const void *HEDLEY_RESTRICT scratch, void* dst, const void* src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch) {
	if(len == 0)
		return;
	if(coefficient == 0) {
		memset(dst, 0, len);
		return;
	}
	const struct gf16_xor_aarch64_scratch* depScratch = (const struct gf16_xor_aarch64_scratch*)scratch;
	if(mutScratch) {
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(cache->jitPage) {
			gf16_xor_aarch64_write_jit(depScratch, cache, coefficient, GF16_XOR_AARCH64_MODE_SET);
			if(cache->singleValid && cache->singleCoefficient == coefficient && cache->singleMode == GF16_XOR_AARCH64_MODE_SET) {
				gf16_xor_aarch64_jit_single_calls++;
				((gf16_xor_aarch64_jit_single_fn)cache->jitPage)(dst, src, len);
				return;
			}
		}
	}
	uint16_t masks[GF16_XOR_AARCH64_LANES];
	gf16_xor_aarch64_build_masks_with_scratch(depScratch, coefficient, masks);
	gf16_xor_aarch64_run_set_blocks(dst, src, len, masks);
}
#endif

void gf16_xor_jit_muladd_aarch64(const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch) {
	if(len == 0)
		return;
	if(coefficient == 0)
		return;
	const struct gf16_xor_aarch64_scratch* depScratch = (const struct gf16_xor_aarch64_scratch*)scratch;
	if(mutScratch) {
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(cache->jitPage) {
			gf16_xor_aarch64_write_jit(depScratch, cache, coefficient, GF16_XOR_AARCH64_MODE_APPLY);
			if(cache->singleValid && cache->singleCoefficient == coefficient && cache->singleMode == GF16_XOR_AARCH64_MODE_APPLY) {
				gf16_xor_aarch64_jit_single_calls++;
				((gf16_xor_aarch64_jit_single_fn)cache->jitPage)(dst, src, len);
				return;
			}
		}
	}
	uint16_t masks[GF16_XOR_AARCH64_LANES];
	gf16_xor_aarch64_build_masks_with_scratch(depScratch, coefficient, masks);
	gf16_xor_aarch64_run_apply_blocks(dst, src, len, masks);
}

void gf16_xor_jit_muladd_prefetch_aarch64(const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch, const void *HEDLEY_RESTRICT prefetch) {
	if(len == 0)
		return;
	if(coefficient == 0)
		return;
	if(prefetch)
		__builtin_prefetch(prefetch, 0, 2);
	const struct gf16_xor_aarch64_scratch* depScratch = (const struct gf16_xor_aarch64_scratch*)scratch;
	if(mutScratch) {
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(cache->jitPage) {
			gf16_xor_aarch64_write_jit(depScratch, cache, coefficient, GF16_XOR_AARCH64_MODE_APPLY);
			if(cache->singleValid && cache->singleCoefficient == coefficient && cache->singleMode == GF16_XOR_AARCH64_MODE_APPLY) {
				gf16_xor_aarch64_jit_single_calls++;
				((gf16_xor_aarch64_jit_single_fn)cache->jitPage)(dst, src, len);
				return;
			}
		}
	}
	uint16_t masks[GF16_XOR_AARCH64_LANES];
	gf16_xor_aarch64_build_masks_with_scratch(depScratch, coefficient, masks);
	gf16_xor_aarch64_run_apply_blocks(dst, src, len, masks);
}

#if defined(PARPAR_INVERT_SUPPORT)
void gf16_xor_jit_muladd_multi_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned regions, size_t offset, void *HEDLEY_RESTRICT dst, const void* const*HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch) {
	void* savedMutScratch = gf16_xor_aarch64_tls_mutScratch;
	gf16_xor_aarch64_tls_mutScratch = mutScratch;
	gf16_muladd_multi(scratch, &gf16_xor_muladd_x_aarch64, 18, regions, offset, dst, src, len, coefficients);
	gf16_xor_aarch64_tls_mutScratch = savedMutScratch;
}

void gf16_xor_jit_muladd_multi_stridepf_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned regions, size_t srcStride, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch, const void* HEDLEY_RESTRICT prefetch) {
	void* savedMutScratch = gf16_xor_aarch64_tls_mutScratch;
	gf16_xor_aarch64_tls_mutScratch = mutScratch;
	gf16_muladd_multi_stridepf(scratch, &gf16_xor_muladd_x_aarch64, 18, regions, srcStride, dst, src, len, coefficients, 0, prefetch);
	gf16_xor_aarch64_tls_mutScratch = savedMutScratch;
}

void gf16_xor_jit_muladd_multi_first_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned regions, size_t offset, void *HEDLEY_RESTRICT dst, const void* const*HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch) {
	void* savedMutScratch = gf16_xor_aarch64_tls_mutScratch;
	gf16_xor_aarch64_tls_mutScratch = mutScratch;
	gf16_muladd_multi(scratch, &gf16_xor_muladd_setfirst_x_aarch64, 18, regions, offset, dst, src, len, coefficients);
	gf16_xor_aarch64_tls_mutScratch = savedMutScratch;
}

void gf16_xor_jit_muladd_multi_stridepf_first_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned regions, size_t srcStride, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch, const void* HEDLEY_RESTRICT prefetch) {
	void* savedMutScratch = gf16_xor_aarch64_tls_mutScratch;
	gf16_xor_aarch64_tls_mutScratch = mutScratch;
	gf16_muladd_multi_stridepf(scratch, &gf16_xor_muladd_setfirst_x_aarch64, 18, regions, srcStride, dst, src, len, coefficients, 0, prefetch);
	gf16_xor_aarch64_tls_mutScratch = savedMutScratch;
}
#endif

void gf16_xor_jit_muladd_multi_packed_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned packedRegions, unsigned regions, void *HEDLEY_RESTRICT dst, const void* HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch) {
	void* savedMutScratch = gf16_xor_aarch64_tls_mutScratch;
	gf16_xor_aarch64_tls_mutScratch = mutScratch;
	gf16_muladd_multi_packed(scratch, &gf16_xor_muladd_x_aarch64, 18, 18, packedRegions, regions, dst, src, len, GF16_XOR_AARCH64_STRIDE, coefficients);
	gf16_xor_aarch64_tls_mutScratch = savedMutScratch;
}

void gf16_xor_jit_muladd_multi_packpf_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned packedRegions, unsigned regions, void *HEDLEY_RESTRICT dst, const void* HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch, const void* HEDLEY_RESTRICT prefetchIn, const void* HEDLEY_RESTRICT prefetchOut) {
	void* savedMutScratch = gf16_xor_aarch64_tls_mutScratch;
	gf16_xor_aarch64_tls_mutScratch = mutScratch;
	gf16_muladd_multi_packpf(scratch, &gf16_xor_muladd_x_aarch64, 18, 18, packedRegions, regions, dst, src, len, GF16_XOR_AARCH64_STRIDE, coefficients, 0, prefetchIn, prefetchOut);
	gf16_xor_aarch64_tls_mutScratch = savedMutScratch;
}

void gf16_xor_jit_muladd_multi_packed_first_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned packedRegions, unsigned regions, void *HEDLEY_RESTRICT dst, const void* HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch) {
	memset(dst, 0, len);
	gf16_xor_jit_muladd_multi_packed_aarch64(scratch, packedRegions, regions, dst, src, len, coefficients, mutScratch);
}

void gf16_xor_jit_muladd_multi_packpf_first_aarch64(const void *HEDLEY_RESTRICT scratch, unsigned packedRegions, unsigned regions, void *HEDLEY_RESTRICT dst, const void* HEDLEY_RESTRICT src, size_t len, const uint16_t *HEDLEY_RESTRICT coefficients, void *HEDLEY_RESTRICT mutScratch, const void* HEDLEY_RESTRICT prefetchIn, const void* HEDLEY_RESTRICT prefetchOut) {
	memset(dst, 0, len);
	gf16_xor_jit_muladd_multi_packpf_aarch64(scratch, packedRegions, regions, dst, src, len, coefficients, mutScratch, prefetchIn, prefetchOut);
}

void gf16_xor_prepare_packed_cksum_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t srcLen, size_t sliceLen, unsigned inputPackSize, unsigned inputNum, size_t chunkLen) {
	ALIGN_TO(16, uint8_t checksum[sizeof(uint8x16_t)]) = {0};
	gf16_prepare_packed(
		dst, src, srcLen, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_prepare_block_aarch64, &gf16_xor_prepare_blocku_aarch64,
		inputPackSize, inputNum, chunkLen, GF16_XOR_AARCH64_PACKED_INTERLEAVE,
		0, srcLen,
		checksum, &gf16_checksum_block_neon, &gf16_checksum_blocku_neon, &gf16_checksum_exp_neon, &gf16_xor_checksum_prepare_aarch64
	);
}

void gf16_xor_prepare_partial_packsum_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t srcLen, size_t sliceLen, unsigned inputPackSize, unsigned inputNum, size_t chunkLen, size_t partOffset, size_t partLen) {
	ALIGN_TO(16, uint8_t checksum[sizeof(uint8x16_t)]);
	void* dstChecksum = gf16_checksum_ptr(dst, sliceLen, GF16_XOR_AARCH64_STRIDE, inputPackSize, inputNum, chunkLen, GF16_XOR_AARCH64_PACKED_INTERLEAVE);
	if(partOffset == 0)
		memset(checksum, 0, sizeof(checksum));
	else
		gf16_xor_checksum_decode_aarch64(checksum, dstChecksum);
	gf16_prepare_packed(
		dst, src, srcLen, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_prepare_block_aarch64, &gf16_xor_prepare_blocku_aarch64,
		inputPackSize, inputNum, chunkLen, GF16_XOR_AARCH64_PACKED_INTERLEAVE,
		partOffset, partLen,
		checksum, &gf16_checksum_block_neon, &gf16_checksum_blocku_neon, &gf16_checksum_exp_neon, &gf16_xor_checksum_prepare_aarch64
	);
	gf16_xor_checksum_encode_aarch64(dstChecksum, checksum);
}

#ifdef PARPAR_INCLUDE_BASIC_OPS
void gf16_xor_prepare_packed_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t srcLen, size_t sliceLen, unsigned inputPackSize, unsigned inputNum, size_t chunkLen) {
	gf16_prepare_packed(
		dst, src, srcLen, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_prepare_block_aarch64, &gf16_xor_prepare_blocku_aarch64,
		inputPackSize, inputNum, chunkLen, GF16_XOR_AARCH64_PACKED_INTERLEAVE,
		0, srcLen,
		NULL, NULL, NULL, NULL, NULL
	);
}
#endif

static HEDLEY_ALWAYS_INLINE int gf16_xor_finish_packed_cksum_internal_aarch64(
	void *HEDLEY_RESTRICT dst, void *HEDLEY_RESTRICT src, size_t sliceLen, unsigned numOutputs, unsigned outputNum, size_t chunkLen, size_t partOffset, size_t partLen
) {
	size_t alignedSliceLen = sliceLen + GF16_XOR_AARCH64_STRIDE-1;
	alignedSliceLen -= alignedSliceLen % GF16_XOR_AARCH64_STRIDE;
	ASSUME(outputNum < numOutputs);
	ASSUME(chunkLen <= alignedSliceLen + GF16_XOR_AARCH64_STRIDE);
	ASSUME(chunkLen % GF16_XOR_AARCH64_STRIDE == 0);
	ASSUME(sliceLen % 2 == 0);
	ASSUME(partOffset % GF16_XOR_AARCH64_STRIDE == 0);
	ASSUME(partOffset + partLen == sliceLen || partLen % GF16_XOR_AARCH64_STRIDE == 0);
	ASSUME(partOffset + partLen <= sliceLen);

	dst = (char*)dst - partOffset;

	ALIGN_TO(16, uint8_t checksum[sizeof(uint8x16_t)]);
	void* cksumPtr = gf16_checksum_ptr(src, alignedSliceLen, GF16_XOR_AARCH64_STRIDE, numOutputs, outputNum, chunkLen, 1);
	gf16_xor_checksum_decode_aarch64(checksum, cksumPtr);
	if(partOffset == 0)
		gf16_checksum_exp_neon(checksum, gf16_exp(65535 - ((alignedSliceLen / GF16_XOR_AARCH64_STRIDE) % 65535)));

	size_t partLeft = partLen;
	if(partOffset + partLen == sliceLen)
		partLeft += GF16_XOR_AARCH64_STRIDE;
	size_t dataChunkLen = chunkLen;
	if(dataChunkLen > alignedSliceLen) dataChunkLen = alignedSliceLen;

	size_t checksumLen = GF16_XOR_AARCH64_STRIDE;
	size_t effectiveLastChunkLen = (alignedSliceLen + checksumLen) % chunkLen;
	if(effectiveLastChunkLen == 0) effectiveLastChunkLen = chunkLen;

	unsigned fullChunks = (unsigned)(alignedSliceLen / dataChunkLen);
	size_t remaining = sliceLen - fullChunks*dataChunkLen;
	size_t chunkStride = chunkLen * numOutputs;
	size_t pos = partOffset % dataChunkLen;
	uint8_t* srcBase = (uint8_t*)src + outputNum * chunkLen;
	for(unsigned chunk = (unsigned)(partOffset / dataChunkLen); chunk < fullChunks; chunk++) {
		uint8_t* _src = srcBase + chunkStride*chunk;
		uint8_t* _dst = (uint8_t*)dst + dataChunkLen*chunk;
		if(dataChunkLen*(chunk+1) > sliceLen) {
			for(; pos<dataChunkLen-GF16_XOR_AARCH64_STRIDE; pos+=GF16_XOR_AARCH64_STRIDE) {
				if(!partLeft) goto finish_done;
				gf16_xor_finish_copy_block_aarch64(_dst + pos, _src + pos);
				gf16_checksum_block_neon(_dst + pos, checksum, GF16_XOR_AARCH64_STRIDE, 0);
				partLeft -= GF16_XOR_AARCH64_STRIDE;
			}
			if(!partLeft) goto finish_done;
			remaining = sliceLen - dataChunkLen*chunk - pos;
			gf16_xor_finish_copy_blocku_aarch64(_dst + pos, _src + pos, remaining);
			gf16_checksum_blocku_neon(_dst + pos, remaining, checksum);
			remaining = 0;
		} else {
			for(; pos<dataChunkLen; pos+=GF16_XOR_AARCH64_STRIDE) {
				if(!partLeft) goto finish_done;
				gf16_xor_finish_copy_block_aarch64(_dst + pos, _src + pos);
				gf16_checksum_block_neon(_dst + pos, checksum, GF16_XOR_AARCH64_STRIDE, 0);
				partLeft -= GF16_XOR_AARCH64_STRIDE;
			}
		}
		pos = 0;
	}

	if(remaining) {
		uint8_t* _src = (uint8_t*)src + outputNum * effectiveLastChunkLen + chunkStride*fullChunks;
		uint8_t* _dst = (uint8_t*)dst + dataChunkLen*fullChunks;
		for(; pos < (remaining - (remaining%GF16_XOR_AARCH64_STRIDE)); pos+=GF16_XOR_AARCH64_STRIDE) {
			if(!partLeft) goto finish_done;
			gf16_xor_finish_copy_block_aarch64(_dst + pos, _src + pos);
			gf16_checksum_block_neon(_dst + pos, checksum, GF16_XOR_AARCH64_STRIDE, 0);
			partLeft -= GF16_XOR_AARCH64_STRIDE;
		}
		if(!partLeft) goto finish_done;
		if(pos < remaining) {
			gf16_xor_finish_copy_blocku_aarch64(_dst + pos, _src + pos, remaining - pos);
			gf16_checksum_blocku_neon(_dst + pos, remaining-pos, checksum);
		}
	}

finish_done:
	if(partOffset + partLen == sliceLen) {
		for(unsigned i=0; i<sizeof(checksum); i++) {
			if(checksum[i])
				return 0;
		}
		return 1;
	}
	gf16_xor_checksum_encode_aarch64(cksumPtr, checksum);
	return 1;
}

int gf16_xor_finish_packed_cksum_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t sliceLen, unsigned numOutputs, unsigned outputNum, size_t chunkLen) {
	return gf16_finish_packed(
		dst, (void*)src, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_finish_copy_block_aarch64, &gf16_xor_finish_copy_blocku_aarch64,
		numOutputs, outputNum, chunkLen, 1,
		0, sliceLen,
		&gf16_checksum_block_neon, &gf16_checksum_blocku_neon, &gf16_checksum_exp_neon, &gf16_xor_finish_block_aarch64,
		sizeof(uint8x16_t)
	);
}

int gf16_xor_finish_partial_packsum_aarch64(void *HEDLEY_RESTRICT dst, void *HEDLEY_RESTRICT src, size_t sliceLen, unsigned numOutputs, unsigned outputNum, size_t chunkLen, size_t partOffset, size_t partLen) {
	return gf16_xor_finish_packed_cksum_internal_aarch64(dst, src, sliceLen, numOutputs, outputNum, chunkLen, partOffset, partLen);
}

#ifdef PARPAR_INCLUDE_BASIC_OPS
void gf16_xor_finish_packed_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t sliceLen, unsigned numOutputs, unsigned outputNum, size_t chunkLen) {
	gf16_finish_packed(
		dst, (void*)src, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_finish_copy_block_aarch64, &gf16_xor_finish_copy_blocku_aarch64,
		numOutputs, outputNum, chunkLen, 1,
		0, sliceLen,
		NULL, NULL, NULL, NULL, sizeof(uint8x16_t)
	);
}
#endif

void* gf16_xor_jit_init_aarch64(int polynomial, int jitOptStrat) {
	struct gf16_xor_aarch64_scratch* ret;
	ALIGN_ALLOC(ret, sizeof(*ret), 16);
	ret->polynomial = (uint16_t)polynomial;
	ret->jitOptStrat = jitOptStrat;
	memset(ret->nibbleDeps, 0, sizeof(ret->nibbleDeps));
	for(unsigned bit=0; bit<16; bit++) {
		uint16_t basisMasks[GF16_XOR_AARCH64_LANES];
		gf16_xor_aarch64_calc_masks((uint16_t)(1u << bit), basisMasks);
		unsigned nibble = bit >> 2;
		unsigned nibbleBit = bit & 3;
		for(unsigned value=0; value<16; value++) {
			if(!(value & (1u << nibbleBit)))
				continue;
			for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
				ret->nibbleDeps[nibble][value][lane] ^= basisMasks[lane];
		}
	}
	return ret;
}

void* gf16_xor_jit_init_mut_aarch64() {
	struct gf16_xor_aarch64_mutscratch* ret;
	ALIGN_ALLOC(ret, sizeof(*ret), 16);
	memset(ret, 0, sizeof(*ret));
	if(gf16_xor_available_aarch64) {
		ret->jitPage = gf16_xor_aarch64_jit_alloc_page(&ret->jitLen);
		if(!ret->jitPage) {
			gf16_xor_available_aarch64 = 0;
		}
	}
	return ret;
}

void gf16_xor_jit_uninit_aarch64(void* scratch) {
	struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)scratch;
	if(!cache)
		return;
	gf16_xor_aarch64_jit_free_page(cache->jitPage, cache->jitLen);
	ALIGN_FREE(cache);
}

#else

void gf16_xor_finish_block_aarch64(void *HEDLEY_RESTRICT dst) {
	UNUSED(dst);
}
void gf16_xor_finish_copy_block_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	UNUSED(dst); UNUSED(src);
}
void gf16_xor_finish_copy_blocku_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t bytes) {
	UNUSED(dst); UNUSED(src); UNUSED(bytes);
}
void* gf16_xor_jit_init_aarch64(int polynomial, int jitOptStrat) {
	UNUSED(polynomial); UNUSED(jitOptStrat);
	return NULL;
}
void* gf16_xor_jit_init_mut_aarch64() {
	return NULL;
}
void gf16_xor_jit_uninit_aarch64(void* scratch) {
	UNUSED(scratch);
}
void gf16_xor_aarch64_reset_jit_stats(void) {
}
void gf16_xor_aarch64_get_jit_stats(uint64_t *singleCalls, uint64_t *multiCalls) {
	if(singleCalls)
		*singleCalls = 0;
	if(multiCalls)
		*multiCalls = 0;
}
void gf16_xor_jit_muladd_aarch64(const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch) {
	UNUSED(scratch); UNUSED(dst); UNUSED(src); UNUSED(len); UNUSED(coefficient); UNUSED(mutScratch);
}
void gf16_xor_jit_muladd_prefetch_aarch64(const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch, const void *HEDLEY_RESTRICT prefetch) {
	UNUSED(scratch); UNUSED(dst); UNUSED(src); UNUSED(len); UNUSED(coefficient); UNUSED(mutScratch); UNUSED(prefetch);
}
#ifdef PARPAR_INVERT_SUPPORT
void gf16_xor_prepare_aarch64(void* dst, const void* src, size_t srcLen) {
	UNUSED(dst); UNUSED(src); UNUSED(srcLen);
}
void gf16_xor_finish_aarch64(void *HEDLEY_RESTRICT dst, size_t len) {
	UNUSED(dst); UNUSED(len);
}
void gf16_xor_jit_mul_aarch64(const void *HEDLEY_RESTRICT scratch, void* dst, const void* src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch) {
	UNUSED(scratch); UNUSED(dst); UNUSED(src); UNUSED(len); UNUSED(coefficient); UNUSED(mutScratch);
}
uint16_t gf16_xor16_replace_word_aarch64(void* data, size_t index, uint16_t newValue) {
	UNUSED(data); UNUSED(index); UNUSED(newValue);
	return 0;
}
#endif
GF16_MULADD_MULTI_FUNCS_STUB(gf16_xor_jit, _aarch64)
GF_PREPARE_PACKED_FUNCS_STUB(gf16_xor, _aarch64)
GF_FINISH_PACKED_FUNCS_STUB(gf16_xor, _aarch64)

#endif
