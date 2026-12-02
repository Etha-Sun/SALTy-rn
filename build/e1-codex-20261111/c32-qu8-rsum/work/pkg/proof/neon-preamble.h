/* Declaration-only parsing prelude; no intrinsic contracts. */
#include "neon_types.h"
#define XNN_ARCH_ARM64 1
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) __builtin_expect(!!(x), 0)
#define NULL ((void *)0)
struct xnn_qs8_rsum_params { char unused; };
void qcp_assert(int);
#define assert(c) qcp_assert(c)
uint32x4_t vmovq_n_u32(uint32_t);
uint16x8_t vmovq_n_u16(uint16_t);
uint8x16_t vld1q_u8(const uint8_t *);
uint16x8_t vpadalq_u8(uint16x8_t,uint8x16_t);
uint32x4_t vpadalq_u16(uint32x4_t,uint16x8_t);
uint8x16_t vmulq_u8(uint8x16_t,uint8x16_t);
uint32_t vaddvq_u32(uint32x4_t);
