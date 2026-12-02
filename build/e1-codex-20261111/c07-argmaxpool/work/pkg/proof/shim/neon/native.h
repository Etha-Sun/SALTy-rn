/* Native-value declarations for rule-tool AST parsing only.
 * Types are the unchanged shared-library definitions. Contracts come solely
 * from neon_contracts.h after X-C lowering, not from this declaration header. */
#include "../../../contracts/neon/neon_types.h"
typedef unsigned long long uintptr_t;
#define NULL ((void*)0)
#define XNN_OOB_READS
void qcp_assert(int c);
#define assert(x) qcp_assert(x)
uint32x4_t vdupq_n_u32(uint32_t);
uint32x4_t vaddq_u32(uint32x4_t,uint32x4_t);
uint32x4_t vcgtq_f32(float32x4_t,float32x4_t);
float32x4_t vbslq_f32(uint32x4_t,float32x4_t,float32x4_t);
uint32x4_t vbslq_u32(uint32x4_t,uint32x4_t,uint32x4_t);
float32x4_t vld1q_f32(const float*);
uint32x4_t vld1q_u32(const uint32_t*);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
uint32x2_t vget_low_u32(uint32x4_t);
uint32x2_t vget_high_u32(uint32x4_t);
void vst1q_f32(float*,float32x4_t);
void vst1q_u32(uint32_t*,uint32x4_t);
void vst1_f32(float*,float32x2_t);
void vst1_u32(uint32_t*,uint32x2_t);
void vst1_lane_f32(float*,float32x2_t,int);
void vst1_lane_u32(uint32_t*,uint32x2_t,int);
