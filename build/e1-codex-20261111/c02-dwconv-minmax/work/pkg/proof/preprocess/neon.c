#include "neon_types.h"
typedef unsigned long uintptr_t;
typedef long intptr_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
void qcp_assert(int c);
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
#define XNN_OOB_READS
#define XNN_UNPREDICTABLE(x) (x)
#define XNN_UNLIKELY(x) (x)
float32x4_t vdupq_n_f32(float);
float32x4_t vld1q_f32(const float*);
float32x4_t vfmaq_f32(float32x4_t,float32x4_t,float32x4_t);
float32x4_t vmulq_f32(float32x4_t,float32x4_t);
float32x4_t vaddq_f32(float32x4_t,float32x4_t);
float32x4_t vmaxq_f32(float32x4_t,float32x4_t);
float32x4_t vminq_f32(float32x4_t,float32x4_t);
void vst1q_f32(float*,float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1_f32(float*,float32x2_t);
void vst1_lane_f32(float*,float32x2_t,int);
#include "../../impl/f32-dwconv-minmax.A-neon.c"
