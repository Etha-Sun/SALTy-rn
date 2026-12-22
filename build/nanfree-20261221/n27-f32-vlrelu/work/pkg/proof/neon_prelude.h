/* Parser declarations only; intrinsic contracts are supplied by the unified library. */
#include "../contracts/neon/neon_types.h"
#define NULL ((void*)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
struct xnn_f32_lrelu_params { struct { float slope; } scalar; };
void qcp_assert(int c);
float32x4_t vdupq_n_f32(float);
float32x4_t vld1q_f32(const float*);
float32x4_t vmulq_f32(float32x4_t, float32x4_t);
int32x4_t vreinterpretq_s32_f32(float32x4_t);
int32x4_t vmovq_n_s32(int32_t);
uint32x4_t vcltq_s32(int32x4_t, int32x4_t);
float32x4_t vbslq_f32(uint32x4_t, float32x4_t, float32x4_t);
void vst1q_f32(float*, float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1_f32(float*, float32x2_t);
void vst1_lane_f32(float*, float32x2_t, int);
