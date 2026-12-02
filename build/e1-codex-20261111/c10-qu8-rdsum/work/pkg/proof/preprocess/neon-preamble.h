/* Declaration-only shim for the approved tool; no intrinsic contracts. */
#include "neon_types.h"
typedef unsigned long long uintptr_t;
struct xnn_qs8_rsum_params { char _; };
#define NULL ((void *)0)
void __assert_fail(const char *, const char *, unsigned int, const char *);
#define assert(c) ((c) ? (void)0 : __assert_fail(#c, __FILE__, __LINE__, __func__))
#define XNN_LIKELY(c) (__builtin_expect(!!(c), 1))
#define XNN_UNPREDICTABLE(c) (!!(c))
static inline size_t min(size_t a, size_t b) { return XNN_UNPREDICTABLE(b < a) ? b : a; }
static inline size_t doz(size_t a, size_t b) { return XNN_UNPREDICTABLE(b < a) ? a - b : 0; }
double floor(double);
uint32x2_t vadd_u32(uint32x2_t a, uint32x2_t b);
uint32x4_t vaddq_u32(uint32x4_t a, uint32x4_t b);
uint32x4_t vaddw_u16(uint32x4_t a, uint16x4_t b);
uint16x8_t vaddw_u8(uint16x8_t a, uint8x8_t b);
uint32x4_t vdupq_n_u32(uint32_t a);
uint32x4_t vextq_u32(uint32x4_t a, uint32x4_t b, int n);
uint16x4_t vget_high_u16(uint16x8_t a);
uint16x4_t vget_low_u16(uint16x8_t a);
uint32x2_t vget_low_u32(uint32x4_t a);
uint8x8_t vget_low_u8(uint8x16_t a);
uint32_t vgetq_lane_u32(uint32x4_t a, int n);
uint32x2_t vld1_u32(const uint32_t *p);
uint8x8_t vld1_u8(const uint8_t *p);
uint32x4_t vld1q_u32(const uint32_t *p);
uint8x16_t vld1q_u8(const uint8_t *p);
uint16x8_t vmovq_n_u16(uint16_t a);
void vst1_u32(uint32_t *p, uint32x2_t a);
void vst1q_u32(uint32_t *p, uint32x4_t a);
