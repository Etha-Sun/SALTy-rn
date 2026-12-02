/* Parser declarations only. Intrinsic contracts are supplied by the unified library. */
#include "neon/neon_types.h"
#define NULL ((void *)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
struct xnn_u8_minmax_params { struct { uint32_t min; uint32_t max; } scalar; };
void qcp_assert(int);
uint8x16_t vdupq_n_u8(uint8_t);
uint8x16_t vld1q_u8(const uint8_t*);
uint8x16_t vmaxq_u8(uint8x16_t, uint8x16_t);
uint8x16_t vminq_u8(uint8x16_t, uint8x16_t);
void vst1q_u8(uint8_t*, uint8x16_t);
uint8x8_t vld1_u8(const uint8_t*);
uint8x8_t vget_low_u8(uint8x16_t);
uint8x8_t vmin_u8(uint8x8_t, uint8x8_t);
uint8x8_t vmax_u8(uint8x8_t, uint8x8_t);
void vst1_u8(uint8_t*, uint8x8_t);
uint32x2_t vreinterpret_u32_u8(uint8x8_t);
uint16x4_t vreinterpret_u16_u8(uint8x8_t);
void vst1_lane_u32(void*, uint32x2_t, int);
void vst1_lane_u16(void*, uint16x4_t, int);
void vst1_lane_u8(uint8_t*, uint8x8_t, int);
uint8x8_t vext_u8(uint8x8_t, uint8x8_t, int);
