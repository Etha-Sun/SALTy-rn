#include "neon_types.h"
typedef unsigned long long uintptr_t;
struct xnn_qs8_rsum_params { char _; };
#define XNN_OOB_READS
#define XNN_UNPREDICTABLE(c) (c)
#define XNN_LIKELY(c) (c)
#define assert(c) ((void)0)
#define NULL ((void*)0)
static inline size_t min(size_t a,size_t b) { return XNN_UNPREDICTABLE(b < a) ? b : a; }
static inline size_t doz(size_t a,size_t b) { return XNN_UNPREDICTABLE(b < a) ? a-b : 0; }
double floor(double);
int32x4_t vdupq_n_s32(int32_t);
int16x8_t vmovq_n_s16(int16_t);
int8x8_t vld1_s8(const int8_t*);
int16x8_t vaddw_s8(int16x8_t,int8x8_t);
int16x4_t vget_low_s16(int16x8_t);
int16x4_t vget_high_s16(int16x8_t);
int32x4_t vaddw_s16(int32x4_t,int16x4_t);
int32x4_t vld1q_s32(const int32_t*);
int32x4_t vaddq_s32(int32x4_t,int32x4_t);
void vst1q_s32(int32_t*,int32x4_t);
int32x2_t vld1_s32(const int32_t*);
int32x2_t vadd_s32(int32x2_t,int32x2_t);
int32x2_t vget_low_s32(int32x4_t);
void vst1_s32(int32_t*,int32x2_t);
int32x4_t vextq_s32(int32x4_t,int32x4_t,int);
int32_t vgetq_lane_s32(int32x4_t,int);
#include "../../variants/qs8-rdsum.A-fixed-rows.c"
