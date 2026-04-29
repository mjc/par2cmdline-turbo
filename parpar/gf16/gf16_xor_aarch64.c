#include "gf16_xor.h"
#include "gf16_global.h"
#include "gf16_muladd_multi.h"
#include "gf16_neon_common.h"
#include <stdbool.h>
#include "../src/cpuid.h"

#include <stdlib.h>
#include <string.h>

#if defined(__APPLE__) && defined(__aarch64__)
# include <pthread.h>
# include <sys/mman.h>
# include <unistd.h>
# include <libkern/OSCacheControl.h>
#endif

int gf16_xor_available_aarch64 = 0;

#if defined(__aarch64__)

static int gf16_xor_aarch64_has_sha3 = 0;

#define GF16_XOR_AARCH64_WORDS 128
#define GF16_XOR_AARCH64_RET 0xD65F03C0u
#define GF16_XOR_AARCH64_SAVE_RESTORE_WORDS 18
#define GF16_XOR_AARCH64_MULTI_CERT_CACHE 8
#define GF16_XOR_AARCH64_SINGLE_JIT_CACHE 4
#define GF16_XOR_AARCH64_MULTI_JIT_CACHE 2
#define GF16_XOR_AARCH64_SINGLE_JIT_MAX_WORDS (GF16_XOR_AARCH64_SAVE_RESTORE_WORDS + 16 + 16 + 4 + 1 + (GF16_XOR_AARCH64_MAX_OPS * 2))

struct gf16_xor_aarch64_scratch {
	uint16_t polynomial;
	uint16_t nibbleDeps[4][16][GF16_XOR_AARCH64_LANES];
};

struct gf16_xor_aarch64_mutscratch {
	uint16_t coefficient;
	uint8_t mode;
	uint8_t valid;
	uint8_t multiValid;
	uint8_t multiSrcCount;
	uint8_t multiSrcScale;
#if defined(__APPLE__)
	void* jitPage;
	size_t jitLen;
	uint8_t multiJitCacheNext;
	void (*jitFn)(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len);
#endif
	uint16_t multiCoefficients[18];
#if defined(__APPLE__)
	struct {
		void* code;
		size_t len;
		uint8_t valid;
		uint8_t srcCount;
		uint8_t srcScale;
		uint16_t coefficients[18];
	} multiJitCache[GF16_XOR_AARCH64_MULTI_JIT_CACHE];
#endif
	struct {
		uint16_t coefficient;
		uint8_t valid;
		gf16_xor_aarch64_certificate certificate;
	} setCache[GF16_XOR_AARCH64_MULTI_CERT_CACHE];
	struct {
		uint16_t coefficient;
		uint8_t valid;
		gf16_xor_aarch64_certificate certificate;
	} applyCache[GF16_XOR_AARCH64_MULTI_CERT_CACHE];
	struct {
		uint16_t coefficient;
		uint8_t mode;
		uint8_t valid;
		uint16_t wordCount;
		uint32_t code[GF16_XOR_AARCH64_SINGLE_JIT_MAX_WORDS];
	} singleJitCache[GF16_XOR_AARCH64_SINGLE_JIT_CACHE];
	gf16_xor_aarch64_certificate certificate;
};

#define GF16_XOR_AARCH64_MODE_SET 1
#define GF16_XOR_AARCH64_MODE_APPLY 2

typedef struct {
	uint64_t lo;
	uint64_t hi;
} gf16_xor_aarch64_vec;

#if defined(__GNUC__)
static __thread void* gf16_xor_aarch64_tls_mutScratch = NULL;
#else
static void* gf16_xor_aarch64_tls_mutScratch = NULL;
#endif

#if defined(__APPLE__)
static HEDLEY_ALWAYS_INLINE size_t gf16_xor_aarch64_jit_pagesize(void) {
	long pageSize = sysconf(_SC_PAGESIZE);
	return pageSize > 0 ? (size_t)pageSize : (size_t)16384;
}

static HEDLEY_ALWAYS_INLINE void* gf16_xor_aarch64_jit_alloc_page(size_t* len) {
	size_t pageLen = gf16_xor_aarch64_jit_pagesize();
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
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_jit_free_page(void* page, size_t len) {
	if(page)
		munmap(page, len);
}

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

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_jit_write_begin(void) {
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
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_jit_write_end(void* page, size_t len) {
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
}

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
	gf16_xor_aarch64_jit_write_begin();
	memcpy(page, src, len);
	gf16_xor_aarch64_jit_write_end(page, len);
	return 1;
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
	gf16_xor_aarch64_has_sha3 = CPU_HAS_NEON_SHA3;
}
#endif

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

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit(
	gf16_xor_aarch64_program* program, uint8_t kind, uint8_t dst, uint8_t src1, uint8_t src2, uint8_t src3
) {
	ASSUME(program->opCount < GF16_XOR_AARCH64_MAX_OPS);
	gf16_xor_aarch64_op* op = &program->ops[program->opCount++];
	op->kind = kind;
	op->dst = dst;
	op->src1 = src1;
	op->src2 = src2;
	op->src3 = src3;
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_pack_op(const gf16_xor_aarch64_op* op);
static HEDLEY_ALWAYS_INLINE gf16_xor_aarch64_op gf16_xor_aarch64_unpack_op(uint32_t packed);

#if defined(__APPLE__)
static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_movz(unsigned reg, uint16_t imm16, unsigned shift) {
	return 0xD2800000u | ((shift & 3u) << 21) | ((uint32_t)imm16 << 5) | (reg & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_add_imm(unsigned rd, unsigned rn, unsigned imm12) {
	return 0x91000000u | ((imm12 & 0xfffu) << 10) | ((rn & 31u) << 5) | (rd & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_add_reg(unsigned rd, unsigned rn, unsigned rm) {
	return 0x8B000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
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

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_ldrq(unsigned vt, unsigned rn, unsigned offsetBytes) {
	return 0x3DC00000u | (((offsetBytes >> 4) & 0xfffu) << 10) | ((rn & 31u) << 5) | (vt & 31u);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_emit_strq(unsigned vt, unsigned rn, unsigned offsetBytes) {
	return 0x3D800000u | (((offsetBytes >> 4) & 0xfffu) << 10) | ((rn & 31u) << 5) | (vt & 31u);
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

static HEDLEY_ALWAYS_INLINE unsigned gf16_xor_aarch64_phys_reg(uint8_t logicalReg) {
	ASSUME(logicalReg < 32);
	return logicalReg;
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_save_preserved(uint32_t** code) {
	write32((*code)++, gf16_xor_aarch64_emit_sub_imm(31, 31, 128));
	for(unsigned lane=8; lane<16; lane++)
		write32((*code)++, gf16_xor_aarch64_emit_strq(lane, 31, (lane - 8) * GF16_XOR_AARCH64_WIDTH));
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_restore_preserved(uint32_t** code) {
	for(unsigned lane=8; lane<16; lane++)
		write32((*code)++, gf16_xor_aarch64_emit_ldrq(lane, 31, (lane - 8) * GF16_XOR_AARCH64_WIDTH));
	write32((*code)++, gf16_xor_aarch64_emit_add_imm(31, 31, 128));
}

typedef void (*gf16_xor_aarch64_jit_multi_fn)(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT srcPtrs, size_t len);

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_multi_key_eq(
	unsigned storedSrcCount, unsigned storedSrcScale, const uint16_t* storedCoefficients,
	unsigned srcCount, const uint16_t* coefficients, unsigned srcScale
) {
	if(storedSrcCount != srcCount || storedSrcScale != srcScale)
		return 0;
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		if(storedCoefficients[srcIndex] != coefficients[srcIndex])
			return 0;
	}
	return 1;
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_multi_key_matches(
	const struct gf16_xor_aarch64_mutscratch* cache, unsigned srcCount,
	const uint16_t* coefficients, unsigned srcScale
) {
	if(!cache->multiValid)
		return 0;
	return gf16_xor_aarch64_multi_key_eq(cache->multiSrcCount, cache->multiSrcScale, cache->multiCoefficients, srcCount, coefficients, srcScale);
}

static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_write_multi_jit(
	struct gf16_xor_aarch64_mutscratch* cache, unsigned srcCount,
	const gf16_xor_aarch64_certificate* const* certificates, const uint16_t* coefficients, unsigned srcScale
) {
	if(gf16_xor_aarch64_multi_key_matches(cache, srcCount, coefficients, srcScale))
		return 1;
	for(unsigned slot=0; slot<GF16_XOR_AARCH64_MULTI_JIT_CACHE; slot++) {
		if(
			cache->multiJitCache[slot].code &&
			cache->multiJitCache[slot].valid &&
			gf16_xor_aarch64_multi_key_eq(
				cache->multiJitCache[slot].srcCount, cache->multiJitCache[slot].srcScale, cache->multiJitCache[slot].coefficients,
				srcCount, coefficients, srcScale
			)
		) {
			if(gf16_xor_aarch64_jit_copy(cache->jitPage, cache->multiJitCache[slot].code, cache->multiJitCache[slot].len)) {
				cache->multiValid = 1;
				cache->multiSrcCount = (uint8_t)srcCount;
				cache->multiSrcScale = (uint8_t)srcScale;
				memcpy(cache->multiCoefficients, coefficients, srcCount * sizeof(uint16_t));
				return 1;
			}
		}
	}
	size_t words = GF16_XOR_AARCH64_SAVE_RESTORE_WORDS + 1 + 16 + 16 + 4 + 1; /* save/restore q8-q15 + movz x3,#0 + load/store dst lanes + loop maintenance + ret */
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		words += 2 + GF16_XOR_AARCH64_LANES; /* ldr source base + add current offset + source lane loads */
		for(uint16_t i=0; i<certificates[srcIndex]->opCount; i++) {
			gf16_xor_aarch64_op op = gf16_xor_aarch64_unpack_op(certificates[srcIndex]->ops[i]);
			switch(op.kind) {
				case GF16_XOR_AARCH64_OP_MOV:
					if(op.dst >= GF16_XOR_AARCH64_LANES || op.src1 >= 32)
						return 0;
					if(op.dst != op.src1)
						words += 1;
				break;
				case GF16_XOR_AARCH64_OP_XOR2:
					if(op.dst >= GF16_XOR_AARCH64_LANES || op.src1 >= 32 || op.src2 >= 32)
						return 0;
					words += 1;
				break;
				case GF16_XOR_AARCH64_OP_XOR3:
					if(op.dst >= GF16_XOR_AARCH64_LANES || op.src1 >= 32 || op.src2 >= 32 || op.src3 >= 32)
						return 0;
					words += gf16_xor_aarch64_has_sha3 ? 1 : 2;
				break;
				default:
					return 0;
			}
		}
	}
	words += (GF16_XOR_AARCH64_STRIDE*srcScale > 4095) ? 2 : 1;
	if(words * sizeof(uint32_t) > cache->jitLen)
		return 0;
	uint32_t codeBuf[words];
	uint32_t* code = codeBuf;
	uint32_t* loop;
	gf16_xor_aarch64_emit_save_preserved(&code);
	write32(code++, gf16_xor_aarch64_emit_movz(3, 0, 0));
	loop = code;
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		write32(code++, gf16_xor_aarch64_emit_ldrq(lane, 0, lane*GF16_XOR_AARCH64_WIDTH));
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++) {
		write32(code++, gf16_xor_aarch64_emit_ldr64(9, 1, srcIndex * sizeof(void*)));
		write32(code++, gf16_xor_aarch64_emit_add_reg(9, 9, 3));
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			write32(code++, gf16_xor_aarch64_emit_ldrq(16 + lane, 9, lane * GF16_XOR_AARCH64_WIDTH));
		for(uint16_t i=0; i<certificates[srcIndex]->opCount; i++) {
			gf16_xor_aarch64_op op = gf16_xor_aarch64_unpack_op(certificates[srcIndex]->ops[i]);
			switch(op.kind) {
				case GF16_XOR_AARCH64_OP_MOV:
					if(op.dst != op.src1)
						write32(code++, gf16_xor_aarch64_emit_mov16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1)));
				break;
				case GF16_XOR_AARCH64_OP_XOR2:
					write32(code++, gf16_xor_aarch64_emit_eor16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1), gf16_xor_aarch64_phys_reg(op.src2)));
				break;
				case GF16_XOR_AARCH64_OP_XOR3:
					if(gf16_xor_aarch64_has_sha3)
						write32(code++, gf16_xor_aarch64_emit_eor3_16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1), gf16_xor_aarch64_phys_reg(op.src2), gf16_xor_aarch64_phys_reg(op.src3)));
					else {
						write32(code++, gf16_xor_aarch64_emit_eor16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1), gf16_xor_aarch64_phys_reg(op.src2)));
						write32(code++, gf16_xor_aarch64_emit_eor16b(op.dst, op.dst, gf16_xor_aarch64_phys_reg(op.src3)));
					}
				break;
				default:
					return 0;
			}
		}
	}
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		write32(code++, gf16_xor_aarch64_emit_strq(lane, 0, lane*GF16_XOR_AARCH64_WIDTH));
	write32(code++, gf16_xor_aarch64_emit_add_imm(0, 0, GF16_XOR_AARCH64_STRIDE));
	if(GF16_XOR_AARCH64_STRIDE*srcScale > 4095) {
		write32(code++, gf16_xor_aarch64_emit_add_imm(3, 3, 4095));
		write32(code++, gf16_xor_aarch64_emit_add_imm(3, 3, GF16_XOR_AARCH64_STRIDE*srcScale - 4095));
	} else {
		write32(code++, gf16_xor_aarch64_emit_add_imm(3, 3, GF16_XOR_AARCH64_STRIDE*srcScale));
	}
	write32(code++, gf16_xor_aarch64_emit_subs_imm(2, 2, GF16_XOR_AARCH64_STRIDE));
	{
		int32_t branchOffset = (int32_t)(loop - code);
		write32(code++, gf16_xor_aarch64_emit_b_cond(branchOffset, 1));
	}
	gf16_xor_aarch64_emit_restore_preserved(&code);
	write32(code++, GF16_XOR_AARCH64_RET);
	size_t codeBytes = (size_t)((uint8_t*)code - (uint8_t*)codeBuf);
	if(!gf16_xor_aarch64_jit_copy(cache->jitPage, codeBuf, codeBytes)) {
		cache->multiValid = 0;
		return 0;
	}
	cache->multiValid = 1;
	cache->multiSrcCount = (uint8_t)srcCount;
	cache->multiSrcScale = (uint8_t)srcScale;
	memcpy(cache->multiCoefficients, coefficients, srcCount * sizeof(uint16_t));
	if(codeBytes <= cache->jitLen) {
		unsigned slot = cache->multiJitCacheNext++ & (GF16_XOR_AARCH64_MULTI_JIT_CACHE - 1);
		if(cache->multiJitCache[slot].code) {
			memcpy(cache->multiJitCache[slot].code, codeBuf, codeBytes);
			cache->multiJitCache[slot].len = codeBytes;
			cache->multiJitCache[slot].valid = 1;
			cache->multiJitCache[slot].srcCount = (uint8_t)srcCount;
			cache->multiJitCache[slot].srcScale = (uint8_t)srcScale;
			memcpy(cache->multiJitCache[slot].coefficients, coefficients, srcCount * sizeof(uint16_t));
		}
	}
	return 1;
}
#endif

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_emit_packed(
	gf16_xor_aarch64_certificate* certificate, uint8_t kind, uint8_t dst, uint8_t src1, uint8_t src2, uint8_t src3
) {
	ASSUME(certificate->opCount < GF16_XOR_AARCH64_MAX_OPS);
	gf16_xor_aarch64_op op;
	op.kind = kind;
	op.dst = dst;
	op.src1 = src1;
	op.src2 = src2;
	op.src3 = src3;
	certificate->ops[certificate->opCount++] = gf16_xor_aarch64_pack_op(&op);
}

static HEDLEY_ALWAYS_INLINE uint32_t gf16_xor_aarch64_pack_op(const gf16_xor_aarch64_op* op) {
	return
		((uint32_t)op->kind) |
		((uint32_t)op->dst << 2) |
		((uint32_t)op->src1 << 6) |
		((uint32_t)op->src2 << 11) |
		((uint32_t)op->src3 << 16);
}

static HEDLEY_ALWAYS_INLINE gf16_xor_aarch64_op gf16_xor_aarch64_unpack_op(uint32_t packed) {
	gf16_xor_aarch64_op op;
	op.kind = packed & 0x3u;
	op.dst = (packed >> 2) & 0xfu;
	op.src1 = (packed >> 6) & 0x1fu;
	op.src2 = (packed >> 11) & 0x1fu;
	op.src3 = (packed >> 16) & 0x1fu;
	return op;
}

static HEDLEY_ALWAYS_INLINE unsigned gf16_xor_aarch64_build_program(
	const struct gf16_xor_aarch64_scratch* scratch, uint16_t coefficient, gf16_xor_aarch64_program* program, int apply
) {
	uint16_t masks[GF16_XOR_AARCH64_LANES];
	gf16_xor_aarch64_build_masks_with_scratch(scratch, coefficient, masks);
	program->opCount = 0;
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++) {
		uint16_t mask = masks[lane];
		uint8_t srcLanes[GF16_XOR_AARCH64_LANES];
		unsigned srcCount = 0;
		if(!mask)
			continue;
		while(mask) {
			srcLanes[srcCount++] = (uint8_t)(16 + __builtin_ctz(mask));
			mask &= (uint16_t)(mask - 1);
		}
		if(apply) {
			if(srcCount == 1) {
				gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR2, lane, lane, srcLanes[0], 0);
			} else {
				unsigned srcIndex = 0;
				for(; srcIndex+1<srcCount; srcIndex += 2)
					gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR3, lane, lane, srcLanes[srcIndex], srcLanes[srcIndex+1]);
				if(srcIndex < srcCount)
					gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR2, lane, lane, srcLanes[srcIndex], 0);
			}
		} else {
			if(srcCount == 1) {
				gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_MOV, lane, srcLanes[0], 0, 0);
			} else if(srcCount == 2) {
				gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR2, lane, srcLanes[0], srcLanes[1], 0);
			} else {
				gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR3, lane, srcLanes[0], srcLanes[1], srcLanes[2]);
				unsigned srcIndex = 3;
				for(; srcIndex+1<srcCount; srcIndex += 2)
					gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR3, lane, lane, srcLanes[srcIndex], srcLanes[srcIndex+1]);
				if(srcIndex < srcCount)
					gf16_xor_aarch64_emit(program, GF16_XOR_AARCH64_OP_XOR2, lane, lane, srcLanes[srcIndex], 0);
			}
		}
	}
	return program->opCount;
}

unsigned gf16_xor_aarch64_build_program_set(uint16_t coefficient, gf16_xor_aarch64_program* program) {
	return gf16_xor_aarch64_build_program(NULL, coefficient, program, 0);
}

unsigned gf16_xor_aarch64_build_program_apply(uint16_t coefficient, gf16_xor_aarch64_program* program) {
	return gf16_xor_aarch64_build_program(NULL, coefficient, program, 1);
}

static HEDLEY_ALWAYS_INLINE unsigned gf16_xor_aarch64_build_certificate(
	const struct gf16_xor_aarch64_scratch* scratch, uint16_t coefficient, gf16_xor_aarch64_certificate* certificate, int apply
) {
	uint16_t masks[GF16_XOR_AARCH64_LANES];
	gf16_xor_aarch64_build_masks_with_scratch(scratch, coefficient, masks);
	certificate->opCount = 0;
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++) {
		uint16_t mask = masks[lane];
		uint8_t srcLanes[GF16_XOR_AARCH64_LANES];
		unsigned srcCount = 0;
		if(!mask)
			continue;
		while(mask) {
			srcLanes[srcCount++] = (uint8_t)(16 + __builtin_ctz(mask));
			mask &= (uint16_t)(mask - 1);
		}
		if(apply) {
			if(srcCount == 1) {
				gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR2, lane, lane, srcLanes[0], 0);
			} else {
				unsigned srcIndex = 0;
				for(; srcIndex+1<srcCount; srcIndex += 2)
					gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR3, lane, lane, srcLanes[srcIndex], srcLanes[srcIndex+1]);
				if(srcIndex < srcCount)
					gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR2, lane, lane, srcLanes[srcIndex], 0);
			}
		} else {
			if(srcCount == 1) {
				gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_MOV, lane, srcLanes[0], 0, 0);
			} else if(srcCount == 2) {
				gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR2, lane, srcLanes[0], srcLanes[1], 0);
			} else {
				gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR3, lane, srcLanes[0], srcLanes[1], srcLanes[2]);
				unsigned srcIndex = 3;
				for(; srcIndex+1<srcCount; srcIndex += 2)
					gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR3, lane, lane, srcLanes[srcIndex], srcLanes[srcIndex+1]);
				if(srcIndex < srcCount)
					gf16_xor_aarch64_emit_packed(certificate, GF16_XOR_AARCH64_OP_XOR2, lane, lane, srcLanes[srcIndex], 0);
			}
		}
	}
	return certificate->opCount;
}

unsigned gf16_xor_aarch64_build_certificate_set(uint16_t coefficient, gf16_xor_aarch64_certificate* certificate) {
	return gf16_xor_aarch64_build_certificate(NULL, coefficient, certificate, 0);
}

unsigned gf16_xor_aarch64_build_certificate_apply(uint16_t coefficient, gf16_xor_aarch64_certificate* certificate) {
	return gf16_xor_aarch64_build_certificate(NULL, coefficient, certificate, 1);
}

void gf16_xor_aarch64_encode_program(const gf16_xor_aarch64_program* program, gf16_xor_aarch64_certificate* certificate) {
	certificate->opCount = program->opCount;
	for(uint16_t i=0; i<program->opCount; i++)
		certificate->ops[i] = gf16_xor_aarch64_pack_op(&program->ops[i]);
}

static HEDLEY_ALWAYS_INLINE gf16_xor_aarch64_vec gf16_xor_aarch64_load_lane(const uint8_t* src, uint8_t lane) {
	gf16_xor_aarch64_vec value;
	value.lo = read64(src + lane*GF16_XOR_AARCH64_WIDTH);
	value.hi = read64(src + lane*GF16_XOR_AARCH64_WIDTH + 8);
	return value;
}

static HEDLEY_ALWAYS_INLINE gf16_xor_aarch64_vec gf16_xor_aarch64_read_reg(
	const gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES], const uint8_t* src, uint8_t reg
) {
	if(reg < GF16_XOR_AARCH64_LANES)
		return regs[reg];
	return gf16_xor_aarch64_load_lane(src, (uint8_t)(reg - 16));
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_store_regs(
	uint8_t* dst, const gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES]
) {
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++) {
		write64(dst + lane*GF16_XOR_AARCH64_WIDTH, regs[lane].lo);
		write64(dst + lane*GF16_XOR_AARCH64_WIDTH + 8, regs[lane].hi);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_apply_ops_to_regs(
	uint16_t opCount, const uint32_t* ops, gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES], const uint8_t* src
) {
	for(uint16_t i=0; i<opCount; i++) {
		gf16_xor_aarch64_op unpacked = gf16_xor_aarch64_unpack_op(ops[i]);
		const gf16_xor_aarch64_op* op = &unpacked;
		gf16_xor_aarch64_vec a = gf16_xor_aarch64_read_reg(regs, src, op->src1);
		switch(op->kind) {
			case GF16_XOR_AARCH64_OP_MOV:
				regs[op->dst] = a;
			break;
			case GF16_XOR_AARCH64_OP_XOR2: {
				gf16_xor_aarch64_vec b = gf16_xor_aarch64_read_reg(regs, src, op->src2);
				regs[op->dst].lo = a.lo ^ b.lo;
				regs[op->dst].hi = a.hi ^ b.hi;
			} break;
			case GF16_XOR_AARCH64_OP_XOR3: {
				gf16_xor_aarch64_vec b = gf16_xor_aarch64_read_reg(regs, src, op->src2);
				gf16_xor_aarch64_vec c = gf16_xor_aarch64_read_reg(regs, src, op->src3);
				regs[op->dst].lo = a.lo ^ b.lo ^ c.lo;
				regs[op->dst].hi = a.hi ^ b.hi ^ c.hi;
			} break;
			default:
				abort();
		}
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_execute_ops(
	uint16_t opCount, const uint32_t* ops, uint8_t* dst, const uint8_t* src, int apply
) {
	gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES];
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++) {
		if(apply)
			regs[lane] = gf16_xor_aarch64_load_lane(dst, lane);
		else
			regs[lane].lo = regs[lane].hi = 0;
	}
	gf16_xor_aarch64_apply_ops_to_regs(opCount, ops, regs, src);
	gf16_xor_aarch64_store_regs(dst, regs);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_execute_certificates_apply(
	unsigned srcCount, const gf16_xor_aarch64_certificate* const* certificates,
	uint8_t* dst, const uint8_t* const* srcList
) {
	gf16_xor_aarch64_vec regs[GF16_XOR_AARCH64_LANES];
	for(uint8_t lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		regs[lane] = gf16_xor_aarch64_load_lane(dst, lane);
	for(unsigned srcIndex=0; srcIndex<srcCount; srcIndex++)
		gf16_xor_aarch64_apply_ops_to_regs(certificates[srcIndex]->opCount, certificates[srcIndex]->ops, regs, srcList[srcIndex]);
	gf16_xor_aarch64_store_regs(dst, regs);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_run_set_blocks(
	void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len,
	const gf16_xor_aarch64_certificate* certificate
) {
	uint8_t* out = (uint8_t*)dst + len;
	const uint8_t* in = (const uint8_t*)src + len;
	if(dst == src) {
		uint8_t tmp[GF16_XOR_AARCH64_STRIDE];
		for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE) {
			gf16_xor_aarch64_execute_certificate_set(certificate, tmp, in + ptr);
			memcpy(out + ptr, tmp, sizeof(tmp));
		}
	} else {
		for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE)
			gf16_xor_aarch64_execute_certificate_set(certificate, out + ptr, in + ptr);
	}
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_run_apply_blocks(
	void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len,
	const gf16_xor_aarch64_certificate* certificate
) {
	uint8_t* out = (uint8_t*)dst + len;
	const uint8_t* in = (const uint8_t*)src + len;
	for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE)
		gf16_xor_aarch64_execute_certificate_apply(certificate, out + ptr, in + ptr);
}

#if defined(__APPLE__)
static HEDLEY_ALWAYS_INLINE int gf16_xor_aarch64_single_jit_key_matches(
	const struct gf16_xor_aarch64_mutscratch* cache, unsigned slot, uint16_t coefficient, uint8_t mode
) {
	return cache->singleJitCache[slot].valid &&
		cache->singleJitCache[slot].coefficient == coefficient &&
		cache->singleJitCache[slot].mode == mode;
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_write_jit(
	struct gf16_xor_aarch64_mutscratch* cache, uint8_t mode
) {
	if(!cache->jitPage) {
		cache->jitFn = NULL;
		cache->multiValid = 0;
		return;
	}
	unsigned cacheSlot = ((unsigned)cache->coefficient ^ (unsigned)mode) & (GF16_XOR_AARCH64_SINGLE_JIT_CACHE - 1);
	if(gf16_xor_aarch64_single_jit_key_matches(cache, cacheSlot, cache->coefficient, mode)) {
		if(gf16_xor_aarch64_jit_copy(cache->jitPage, cache->singleJitCache[cacheSlot].code, cache->singleJitCache[cacheSlot].wordCount * sizeof(uint32_t))) {
			cache->jitFn = (void(*)(void *HEDLEY_RESTRICT, const void *HEDLEY_RESTRICT, size_t))cache->jitPage;
			cache->multiValid = 0;
			return;
		}
	}
	size_t words = GF16_XOR_AARCH64_SAVE_RESTORE_WORDS + 16 + 16 + 4 + 1; /* save/restore q8-q15 + source loads + output stores + loop maintenance + ret */
	if(mode == GF16_XOR_AARCH64_MODE_APPLY)
		words += 16;
	else
		words += 16; /* zero v0-v15 so untouched SET lanes stay zero */
	for(uint16_t i=0; i<cache->certificate.opCount; i++) {
		gf16_xor_aarch64_op op = gf16_xor_aarch64_unpack_op(cache->certificate.ops[i]);
		switch(op.kind) {
			case GF16_XOR_AARCH64_OP_MOV:
				if(op.dst >= GF16_XOR_AARCH64_LANES || op.src1 >= 32) {
					cache->jitFn = NULL;
					cache->multiValid = 0;
					return;
				}
				if(op.dst != op.src1)
					words += 1;
			break;
			case GF16_XOR_AARCH64_OP_XOR2:
				if(op.dst >= GF16_XOR_AARCH64_LANES || op.src1 >= 32 || op.src2 >= 32) {
					cache->jitFn = NULL;
					cache->multiValid = 0;
					return;
				}
				words += 1;
			break;
			case GF16_XOR_AARCH64_OP_XOR3:
				if(op.dst >= GF16_XOR_AARCH64_LANES || op.src1 >= 32 || op.src2 >= 32 || op.src3 >= 32) {
					cache->jitFn = NULL;
					cache->multiValid = 0;
					return;
				}
				words += gf16_xor_aarch64_has_sha3 ? 1 : 2;
			break;
			default:
				cache->jitFn = NULL;
				cache->multiValid = 0;
				return;
		}
	}
	if(words * sizeof(uint32_t) > cache->jitLen) {
		cache->jitFn = NULL;
		cache->multiValid = 0;
		return;
	}
	ASSUME(words <= GF16_XOR_AARCH64_SINGLE_JIT_MAX_WORDS);
	uint32_t codeBuf[words];
	uint32_t* code = codeBuf;
	gf16_xor_aarch64_emit_save_preserved(&code);
	uint32_t* loop = code;
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		write32(code++, gf16_xor_aarch64_emit_ldrq(16 + lane, 1, lane*GF16_XOR_AARCH64_WIDTH));
	if(mode == GF16_XOR_AARCH64_MODE_APPLY) {
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			write32(code++, gf16_xor_aarch64_emit_ldrq(lane, 0, lane*GF16_XOR_AARCH64_WIDTH));
	} else {
		for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
			write32(code++, gf16_xor_aarch64_emit_eor16b(lane, lane, lane));
	}
	for(uint16_t i=0; i<cache->certificate.opCount; i++) {
		gf16_xor_aarch64_op op = gf16_xor_aarch64_unpack_op(cache->certificate.ops[i]);
		switch(op.kind) {
			case GF16_XOR_AARCH64_OP_MOV:
				if(op.dst != op.src1)
					write32(code++, gf16_xor_aarch64_emit_mov16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1)));
			break;
			case GF16_XOR_AARCH64_OP_XOR2:
				write32(code++, gf16_xor_aarch64_emit_eor16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1), gf16_xor_aarch64_phys_reg(op.src2)));
			break;
				case GF16_XOR_AARCH64_OP_XOR3:
					if(gf16_xor_aarch64_has_sha3)
						write32(code++, gf16_xor_aarch64_emit_eor3_16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1), gf16_xor_aarch64_phys_reg(op.src2), gf16_xor_aarch64_phys_reg(op.src3)));
					else {
						write32(code++, gf16_xor_aarch64_emit_eor16b(op.dst, gf16_xor_aarch64_phys_reg(op.src1), gf16_xor_aarch64_phys_reg(op.src2)));
						write32(code++, gf16_xor_aarch64_emit_eor16b(op.dst, op.dst, gf16_xor_aarch64_phys_reg(op.src3)));
					}
			break;
			default:
				cache->jitFn = NULL;
				cache->multiValid = 0;
				return;
		}
	}
	for(unsigned lane=0; lane<GF16_XOR_AARCH64_LANES; lane++)
		write32(code++, gf16_xor_aarch64_emit_strq(lane, 0, lane*GF16_XOR_AARCH64_WIDTH));
	write32(code++, gf16_xor_aarch64_emit_add_imm(0, 0, GF16_XOR_AARCH64_STRIDE));
	write32(code++, gf16_xor_aarch64_emit_add_imm(1, 1, GF16_XOR_AARCH64_STRIDE));
	write32(code++, gf16_xor_aarch64_emit_subs_imm(2, 2, GF16_XOR_AARCH64_STRIDE));
	write32(code, gf16_xor_aarch64_emit_b_cond((int32_t)(loop - code), 1));
	code++;
	gf16_xor_aarch64_emit_restore_preserved(&code);
	write32(code++, GF16_XOR_AARCH64_RET);
	size_t codeBytes = (size_t)((uint8_t*)code - (uint8_t*)codeBuf);
	if(!gf16_xor_aarch64_jit_copy(cache->jitPage, codeBuf, codeBytes)) {
		cache->jitFn = NULL;
		cache->multiValid = 0;
		return;
	}
	cache->singleJitCache[cacheSlot].coefficient = cache->coefficient;
	cache->singleJitCache[cacheSlot].mode = mode;
	cache->singleJitCache[cacheSlot].valid = 1;
	cache->singleJitCache[cacheSlot].wordCount = (uint16_t)(codeBytes / sizeof(uint32_t));
	memcpy(cache->singleJitCache[cacheSlot].code, codeBuf, codeBytes);
	cache->jitFn = (void(*)(void *HEDLEY_RESTRICT, const void *HEDLEY_RESTRICT, size_t))cache->jitPage;
	cache->multiValid = 0;
}
#endif

static HEDLEY_ALWAYS_INLINE const gf16_xor_aarch64_certificate* gf16_xor_aarch64_get_cached_set_certificate(
	const struct gf16_xor_aarch64_scratch* scratch, struct gf16_xor_aarch64_mutscratch* cache, uint16_t coefficient
);
static HEDLEY_ALWAYS_INLINE const gf16_xor_aarch64_certificate* gf16_xor_aarch64_get_cached_apply_certificate(
	const struct gf16_xor_aarch64_scratch* scratch, struct gf16_xor_aarch64_mutscratch* cache, uint16_t coefficient
);

static HEDLEY_ALWAYS_INLINE const gf16_xor_aarch64_certificate* gf16_xor_aarch64_get_certificate(
	const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT mutScratch, uint16_t coefficient, uint8_t mode,
	gf16_xor_aarch64_certificate* localCertificate
) {
	const struct gf16_xor_aarch64_scratch* depScratch = (const struct gf16_xor_aarch64_scratch*)scratch;
	if(mutScratch) {
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(!cache->valid || cache->coefficient != coefficient || cache->mode != mode) {
			cache->coefficient = coefficient;
			cache->mode = mode;
			cache->valid = 1;
			if(mode == GF16_XOR_AARCH64_MODE_SET)
				cache->certificate = *gf16_xor_aarch64_get_cached_set_certificate(depScratch, cache, coefficient);
			else
				cache->certificate = *gf16_xor_aarch64_get_cached_apply_certificate(depScratch, cache, coefficient);
#if defined(__APPLE__)
			gf16_xor_aarch64_write_jit(cache, mode);
#endif
		}
		return &cache->certificate;
	}
	if(mode == GF16_XOR_AARCH64_MODE_SET)
		gf16_xor_aarch64_build_certificate(depScratch, coefficient, localCertificate, 0);
	else
		gf16_xor_aarch64_build_certificate(depScratch, coefficient, localCertificate, 1);
	return localCertificate;
}

static HEDLEY_ALWAYS_INLINE const gf16_xor_aarch64_certificate* gf16_xor_aarch64_get_cached_set_certificate(
	const struct gf16_xor_aarch64_scratch* scratch, struct gf16_xor_aarch64_mutscratch* cache, uint16_t coefficient
) {
	unsigned slot = coefficient & (GF16_XOR_AARCH64_MULTI_CERT_CACHE - 1);
	if(!cache->setCache[slot].valid || cache->setCache[slot].coefficient != coefficient) {
		cache->setCache[slot].coefficient = coefficient;
		cache->setCache[slot].valid = 1;
		gf16_xor_aarch64_build_certificate(scratch, coefficient, &cache->setCache[slot].certificate, 0);
	}
	return &cache->setCache[slot].certificate;
}

static HEDLEY_ALWAYS_INLINE const gf16_xor_aarch64_certificate* gf16_xor_aarch64_get_cached_apply_certificate(
	const struct gf16_xor_aarch64_scratch* scratch, struct gf16_xor_aarch64_mutscratch* cache, uint16_t coefficient
) {
	unsigned slot = coefficient & (GF16_XOR_AARCH64_MULTI_CERT_CACHE - 1);
	if(!cache->applyCache[slot].valid || cache->applyCache[slot].coefficient != coefficient) {
		cache->applyCache[slot].coefficient = coefficient;
		cache->applyCache[slot].valid = 1;
		gf16_xor_aarch64_build_certificate(scratch, coefficient, &cache->applyCache[slot].certificate, 1);
	}
	return &cache->applyCache[slot].certificate;
}

void gf16_xor_aarch64_execute_program_set(const gf16_xor_aarch64_program* program, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	gf16_xor_aarch64_certificate certificate;
	gf16_xor_aarch64_encode_program(program, &certificate);
	gf16_xor_aarch64_execute_ops(certificate.opCount, certificate.ops, (uint8_t*)dst, (const uint8_t*)src, 0);
}

void gf16_xor_aarch64_execute_program_apply(const gf16_xor_aarch64_program* program, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	gf16_xor_aarch64_certificate certificate;
	gf16_xor_aarch64_encode_program(program, &certificate);
	gf16_xor_aarch64_execute_ops(certificate.opCount, certificate.ops, (uint8_t*)dst, (const uint8_t*)src, 1);
}

void gf16_xor_aarch64_execute_certificate_set(const gf16_xor_aarch64_certificate* certificate, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	gf16_xor_aarch64_execute_ops(certificate->opCount, certificate->ops, (uint8_t*)dst, (const uint8_t*)src, 0);
}

void gf16_xor_aarch64_execute_certificate_apply(const gf16_xor_aarch64_certificate* certificate, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	gf16_xor_aarch64_execute_ops(certificate->opCount, certificate->ops, (uint8_t*)dst, (const uint8_t*)src, 1);
}

int gf16_xor_aarch64_test_multi_jit(void *HEDLEY_RESTRICT mutScratch, unsigned srcCount, const gf16_xor_aarch64_certificate* const* certificates, unsigned srcScale, void *HEDLEY_RESTRICT dst, const void* const* HEDLEY_RESTRICT srcList, size_t len) {
#if defined(__APPLE__)
	struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
	uint16_t coefficients[18];
	if(!cache || !cache->jitPage)
		return 0;
	cache->multiValid = 0;
	for(unsigned i=0; i<srcCount; i++)
		coefficients[i] = (uint16_t)(i + 1);
	if(!gf16_xor_aarch64_write_multi_jit(cache, srcCount, certificates, coefficients, srcScale))
		return 0;
	((gf16_xor_aarch64_jit_multi_fn)cache->jitPage)(dst, srcList, len);
	cache->valid = 0;
	cache->jitFn = NULL;
	cache->multiValid = 0;
	return 1;
#else
	UNUSED(mutScratch); UNUSED(srcCount); UNUSED(certificates); UNUSED(srcScale); UNUSED(dst); UNUSED(srcList); UNUSED(len);
	return 0;
#endif
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_aarch64_prepare_block_scalar(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	uint16_t* out = (uint16_t*)dst;
	const uint16_t* in = (const uint16_t*)src;
	memset(out, 0, GF16_XOR_AARCH64_STRIDE);
	
	for(unsigned group=0; group<8; group++) {
		for(unsigned word=0; word<16; word++) {
			uint16_t value = in[group*16 + word];
			uint16_t bitMask = (uint16_t)(1u << word);
			for(unsigned lane=0; lane<8; lane++) {
				if(value & (uint16_t)(1u << (15 - lane)))
					out[lane*8 + group] |= bitMask;
			}
			for(unsigned lane=0; lane<8; lane++) {
				if(value & (uint16_t)(1u << (7 - lane)))
					out[64 + lane*8 + group] |= bitMask;
			}
		}
	}
}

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

static HEDLEY_ALWAYS_INLINE void gf16_xor_prepare_block_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	gf16_xor_aarch64_prepare_block_scalar(dst, src);
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_prepare_block_insitu_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	uint8_t tmp[GF16_XOR_AARCH64_STRIDE];
	gf16_xor_aarch64_prepare_block_scalar(tmp, src);
	memcpy(dst, tmp, sizeof(tmp));
}

static HEDLEY_ALWAYS_INLINE void gf16_xor_prepare_blocku_aarch64(void* dst, const void* src, size_t remaining) {
	uint8_t tmp[GF16_XOR_AARCH64_STRIDE] = {0};
	memcpy(tmp, src, remaining);
	gf16_xor_aarch64_prepare_block_scalar(dst, tmp);
}

void gf16_xor_finish_block_aarch64(void *HEDLEY_RESTRICT dst);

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
	gf16_xor_aarch64_finish_block_scalar(dst);
}

void gf16_xor_finish_copy_block_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src) {
	uint8_t tmp[GF16_XOR_AARCH64_STRIDE];
	memcpy(tmp, src, sizeof(tmp));
	gf16_xor_aarch64_finish_block_scalar(tmp);
	memcpy(dst, tmp, sizeof(tmp));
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
	for(int srcIndex=0; srcIndex<srcCount; srcIndex++) {
		if(!coefficients[srcIndex])
			continue;
		if(coefficients[srcIndex] == 1) {
			addIndices[addCount++] = (unsigned)srcIndex;
			continue;
		}
		activeCoefficients[activeCount] = coefficients[srcIndex];
		activeIndices[activeCount] = (unsigned)srcIndex;
		activeCount++;
	}

	if(addCount) {
		for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE) {
			uint8_t* dst = _dst + ptr;
			for(unsigned addIndex=0; addIndex<addCount; addIndex++) {
				const uint8_t* src = srcList[addIndices[addIndex]] + ptr*srcScale;
				for(unsigned i=0; i<GF16_XOR_AARCH64_STRIDE; i++)
					dst[i] ^= src[i];
			}
		}
	}

	if(gf16_xor_aarch64_tls_mutScratch && activeCount) {
#if defined(__APPLE__)
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)gf16_xor_aarch64_tls_mutScratch;
		if(cache->jitPage && gf16_xor_aarch64_multi_key_matches(cache, activeCount, activeCoefficients, srcScale)) {
			const uint8_t* baseSrcList[18];
			uint8_t* dstBase = _dst - len;
			for(unsigned srcIndex=0; srcIndex<activeCount; srcIndex++)
				baseSrcList[srcIndex] = srcList[activeIndices[srcIndex]] - len*srcScale;
			((gf16_xor_aarch64_jit_multi_fn)cache->jitPage)(dstBase, baseSrcList, len);
			cache->valid = 0;
			cache->jitFn = NULL;
			return;
		}
#endif
	}

	gf16_xor_aarch64_certificate certificates[18];
	const gf16_xor_aarch64_certificate* certificatePtrs[18];
	const gf16_xor_aarch64_certificate* builtCertificatePtrs[18];
	uint16_t builtCoefficients[18];
	unsigned builtCount = 0;
	for(unsigned activeIndex=0; activeIndex<activeCount; activeIndex++) {
		unsigned srcIndex = activeIndices[activeIndex];
		unsigned existing = builtCount;
		for(unsigned i=0; i<builtCount; i++) {
			if(coefficients[srcIndex] == builtCoefficients[i]) {
				existing = i;
				break;
			}
		}
		if(existing == builtCount) {
			if(gf16_xor_aarch64_tls_mutScratch) {
				builtCertificatePtrs[builtCount] = gf16_xor_aarch64_get_cached_apply_certificate(
					depScratch,
					(struct gf16_xor_aarch64_mutscratch*)gf16_xor_aarch64_tls_mutScratch,
					coefficients[srcIndex]
				);
			} else {
				gf16_xor_aarch64_build_certificate(depScratch, coefficients[srcIndex], &certificates[builtCount], 1);
				builtCertificatePtrs[builtCount] = &certificates[builtCount];
			}
			builtCoefficients[builtCount] = coefficients[srcIndex];
			existing = builtCount++;
		}
		certificatePtrs[activeIndex] = builtCertificatePtrs[existing];
		srcList[activeIndex] = srcList[srcIndex];
	}

	if(gf16_xor_aarch64_tls_mutScratch && activeCount) {
#if defined(__APPLE__)
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)gf16_xor_aarch64_tls_mutScratch;
		if(cache->jitPage && gf16_xor_aarch64_write_multi_jit(cache, activeCount, certificatePtrs, activeCoefficients, srcScale)) {
			const uint8_t* baseSrcList[18];
			uint8_t* dstBase = _dst - len;
			for(unsigned srcIndex=0; srcIndex<activeCount; srcIndex++)
				baseSrcList[srcIndex] = srcList[srcIndex] - len*srcScale;
			((gf16_xor_aarch64_jit_multi_fn)cache->jitPage)(dstBase, baseSrcList, len);
			cache->valid = 0;
			cache->jitFn = NULL;
			return;
		}
#endif
		if(srcScale == 1) {
			uint8_t* dstBase = _dst - len;
			for(unsigned srcIndex=0; srcIndex<activeCount; srcIndex++) {
				gf16_xor_jit_muladd_aarch64(
					scratch,
					dstBase,
					srcList[srcIndex] - len,
					len,
					coefficients[srcIndex],
					gf16_xor_aarch64_tls_mutScratch
				);
			}
			return;
		}
	}

	for(intptr_t ptr = -(intptr_t)len; ptr; ptr += GF16_XOR_AARCH64_STRIDE) {
		uint8_t* dst = _dst + ptr;
		const uint8_t* blockSrcList[18];
		for(unsigned srcIndex=0; srcIndex<activeCount; srcIndex++)
			blockSrcList[srcIndex] = srcList[srcIndex] + ptr*srcScale;
		if(activeCount)
			gf16_xor_aarch64_execute_certificates_apply(activeCount, certificatePtrs, dst, blockSrcList);
		else {
			(void)scratch;
		}
	}
}

#ifdef PARPAR_INVERT_SUPPORT
void gf16_xor_jit_mul_aarch64(const void *HEDLEY_RESTRICT scratch, void* dst, const void* src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch) {
	UNUSED(scratch);
	if(len == 0)
		return;
	if(coefficient == 0) {
		memset(dst, 0, len);
		return;
	}
	gf16_xor_aarch64_certificate localCertificate;
	const gf16_xor_aarch64_certificate* certificate = gf16_xor_aarch64_get_certificate(scratch, mutScratch, coefficient, GF16_XOR_AARCH64_MODE_SET, &localCertificate);
	if(mutScratch) {
#if defined(__APPLE__)
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(cache->jitFn) {
			cache->jitFn(dst, src, len);
			return;
		}
#endif
	}
	gf16_xor_aarch64_run_set_blocks(dst, src, len, certificate);
}
#endif

void gf16_xor_jit_muladd_aarch64(const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch) {
	UNUSED(scratch);
	if(len == 0)
		return;
	if(coefficient == 0)
		return;
	gf16_xor_aarch64_certificate localCertificate;
	const gf16_xor_aarch64_certificate* certificate = gf16_xor_aarch64_get_certificate(scratch, mutScratch, coefficient, GF16_XOR_AARCH64_MODE_APPLY, &localCertificate);
	if(mutScratch) {
#if defined(__APPLE__)
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(cache->jitFn) {
			cache->jitFn(dst, src, len);
			return;
		}
#endif
	}
	gf16_xor_aarch64_run_apply_blocks(dst, src, len, certificate);
}

void gf16_xor_jit_muladd_prefetch_aarch64(const void *HEDLEY_RESTRICT scratch, void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t len, uint16_t coefficient, void *HEDLEY_RESTRICT mutScratch, const void *HEDLEY_RESTRICT prefetch) {
	UNUSED(scratch);
	if(len == 0)
		return;
	if(coefficient == 0)
		return;
	if(prefetch)
		__builtin_prefetch(prefetch, 0, 2);
	gf16_xor_aarch64_certificate localCertificate;
	const gf16_xor_aarch64_certificate* certificate = gf16_xor_aarch64_get_certificate(scratch, mutScratch, coefficient, GF16_XOR_AARCH64_MODE_APPLY, &localCertificate);
	if(mutScratch) {
#if defined(__APPLE__)
		struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)mutScratch;
		if(cache->jitFn) {
			cache->jitFn(dst, src, len);
			return;
		}
#endif
	}
	gf16_xor_aarch64_run_apply_blocks(dst, src, len, certificate);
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

void gf16_xor_prepare_packed_cksum_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t srcLen, size_t sliceLen, unsigned inputPackSize, unsigned inputNum, size_t chunkLen) {
	ALIGN_TO(16, uint8_t checksum[sizeof(uint8x16_t)]) = {0};
	gf16_prepare_packed(
		dst, src, srcLen, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_prepare_block_aarch64, &gf16_xor_prepare_blocku_aarch64,
		inputPackSize, inputNum, chunkLen, 1,
		0, srcLen,
		checksum, &gf16_checksum_block_neon, &gf16_checksum_blocku_neon, &gf16_checksum_exp_neon, &gf16_xor_checksum_prepare_aarch64
	);
}

void gf16_xor_prepare_partial_packsum_aarch64(void *HEDLEY_RESTRICT dst, const void *HEDLEY_RESTRICT src, size_t srcLen, size_t sliceLen, unsigned inputPackSize, unsigned inputNum, size_t chunkLen, size_t partOffset, size_t partLen) {
	ALIGN_TO(16, uint8_t checksum[sizeof(uint8x16_t)]);
	void* dstChecksum = gf16_checksum_ptr(dst, sliceLen, GF16_XOR_AARCH64_STRIDE, inputPackSize, inputNum, chunkLen, 1);
	if(partOffset == 0)
		memset(checksum, 0, sizeof(checksum));
	else
		gf16_xor_checksum_decode_aarch64(checksum, dstChecksum);
	gf16_prepare_packed(
		dst, src, srcLen, sliceLen, GF16_XOR_AARCH64_STRIDE,
		&gf16_xor_prepare_block_aarch64, &gf16_xor_prepare_blocku_aarch64,
		inputPackSize, inputNum, chunkLen, 1,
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
		inputPackSize, inputNum, chunkLen, 1,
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
	return gf16_xor_finish_packed_cksum_internal_aarch64(dst, (void*)src, sliceLen, numOutputs, outputNum, chunkLen, 0, sliceLen);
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
	UNUSED(jitOptStrat);
	struct gf16_xor_aarch64_scratch* ret;
	ALIGN_ALLOC(ret, sizeof(*ret), 16);
	ret->polynomial = (uint16_t)polynomial;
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
#if defined(__APPLE__)
	if(gf16_xor_available_aarch64) {
		ret->jitPage = gf16_xor_aarch64_jit_alloc_page(&ret->jitLen);
		if(!ret->jitPage) {
			ALIGN_FREE(ret);
			gf16_xor_available_aarch64 = 0;
			return NULL;
		}
		for(unsigned slot=0; slot<GF16_XOR_AARCH64_MULTI_JIT_CACHE; slot++)
			ret->multiJitCache[slot].code = malloc(ret->jitLen);
	}
#endif
	return ret;
}

void gf16_xor_jit_uninit_aarch64(void* scratch) {
	struct gf16_xor_aarch64_mutscratch* cache = (struct gf16_xor_aarch64_mutscratch*)scratch;
	if(!cache)
		return;
#if defined(__APPLE__)
	gf16_xor_aarch64_jit_free_page(cache->jitPage, cache->jitLen);
	for(unsigned slot=0; slot<GF16_XOR_AARCH64_MULTI_JIT_CACHE; slot++)
		free(cache->multiJitCache[slot].code);
#endif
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
