/* Parser declarations; proof contracts come from the pinned unified library. */
#include "neon_types.h"
#define NULL ((void*)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
struct xnn_f32_default_params { char unused; };
void qcp_assert(int c);
float32x4_t vld1q_f32(const float*);
float32x4_t vminq_f32(float32x4_t, float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1q_f32(float*, float32x4_t);
void vst1_f32(float*, float32x2_t);
void vst1_lane_f32(float*, float32x2_t, int);
