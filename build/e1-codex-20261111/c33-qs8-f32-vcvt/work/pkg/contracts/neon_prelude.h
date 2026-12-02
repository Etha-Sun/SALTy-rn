/* Parser declarations; the proof uses unmodified shared contracts. */
#include "../deps/intrinsics-v1.7.4/neon/neon_types.h"
#define NULL ((void*)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
struct xnn_qs8_f32_cvt_params {
  struct { int32_t zero_point; float scale; } scalar;
};
void qcp_assert(int);
int16x8_t vdupq_n_s16(int16_t);
float32x4_t vdupq_n_f32(float);
int8x8_t vld1_s8(const int8_t*);
int16x8_t vaddw_s8(int16x8_t,int8x8_t);
int16x4_t vget_low_s16(int16x8_t);
int16x4_t vget_high_s16(int16x8_t);
int32x4_t vmovl_s16(int16x4_t);
float32x4_t vcvtq_f32_s32(int32x4_t);
float32x4_t vmulq_f32(float32x4_t,float32x4_t);
void vst1q_f32(float*,float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1_f32(float*,float32x2_t);
void vst1_lane_f32(float*,float32x2_t,int);
