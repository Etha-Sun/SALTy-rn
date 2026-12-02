/* Parse-only intrinsic declarations. Contracts come from the pinned shared library. */
#include "intrinsics-v1.7.5/neon/neon_types.h"
#define NULL ((void*)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
struct xnn_qu8_f32_cvt_params { struct { int32_t zero_point; float scale; } scalar; };
int16x8_t vdupq_n_s16(int16_t);
float32x4_t vdupq_n_f32(float);
uint8x8_t vld1_u8(const uint8_t*);
uint16x8_t vreinterpretq_u16_s16(int16x8_t);
uint16x8_t vaddw_u8(uint16x8_t, uint8x8_t);
int16x8_t vreinterpretq_s16_u16(uint16x8_t);
int16x4_t vget_low_s16(int16x8_t);
int16x4_t vget_high_s16(int16x8_t);
int32x4_t vmovl_s16(int16x4_t);
float32x4_t vcvtq_f32_s32(int32x4_t);
float32x4_t vmulq_f32(float32x4_t, float32x4_t);
void vst1q_f32(float*, float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1_f32(float*, float32x2_t);
void vst1_lane_f32(float*, float32x2_t, int);
