#include "neon_types.h"
struct xnn_qs8_rsum_params { char unused; };
#define XNN_OOB_READS
#define XNN_ALIGN(n)
#define XNN_UNLIKELY(c) (c)
#define XNN_ARCH_ARM64 1
#define assert(c) ((void)0)
#define NULL ((void*)0)
int32x4_t vmovq_n_s32(int32_t);
int16x8_t vmovq_n_s16(int16_t);
int8x16_t vld1q_s8(const int8_t*);
int16x8_t vpadalq_s8(int16x8_t,int8x16_t);
int32x4_t vpadalq_s16(int32x4_t,int16x8_t);
int8x16_t vmulq_s8(int8x16_t,int8x16_t);
int32_t vaddvq_s32(int32x4_t);
