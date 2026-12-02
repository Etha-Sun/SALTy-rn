#ifndef VEKTO_SHIM_ARM_NEON_H
#define VEKTO_SHIM_ARM_NEON_H
/* Declaration-only AArch64 NEON shim for the rule tool (contracts live in contracts/neon/qcpo_contracts.h, on the
   tool-generated out-parameter operations). float32x4_t = four 32-bit lane patterns (QCP-001: float lanes as bits);
   float32x2_t = one 64-bit register (lane k = bits [32k, 32k+32)). */
#include <stdint.h>
typedef struct float32x4_t { unsigned int s0; unsigned int s1; unsigned int s2; unsigned int s3; } float32x4_t;
typedef unsigned long long float32x2_t;
typedef struct int32x4_t { unsigned int s0; unsigned int s1; unsigned int s2; unsigned int s3; } int32x4_t;
typedef struct uint32x4_t { unsigned int s0; unsigned int s1; unsigned int s2; unsigned int s3; } uint32x4_t;

float32x4_t vld1q_dup_f32(const float *p);
float32x4_t vld1q_f32(const float *p);
float32x4_t vmaxq_f32(float32x4_t a, float32x4_t b);
float32x2_t vget_low_f32(float32x4_t a);
float32x2_t vget_high_f32(float32x4_t a);
float32x2_t vmax_f32(float32x2_t a, float32x2_t b);
float32x2_t vpmax_f32(float32x2_t a, float32x2_t b);
float32x2_t vld1_f32(const float *p);
float32x2_t vld1_dup_f32(const float *p);
float vget_lane_f32(float32x2_t a, int lane);

/* parse support only: used by unreferenced wrappers of the real f32-neon.h (removed by R20) */
float32x4_t vaddq_f32(float32x4_t a, float32x4_t b);
float32x4_t vsubq_f32(float32x4_t a, float32x4_t b);
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b);
float32x4_t vminq_f32(float32x4_t a, float32x4_t b);
float32x4_t vrecpeq_f32(float32x4_t a);
float32x4_t vrecpsq_f32(float32x4_t a, float32x4_t b);
float32x4_t vabsq_f32(float32x4_t a);
float32x4_t vnegq_f32(float32x4_t a);
float32x4_t vdivq_f32(float32x4_t a, float32x4_t b);
float32x4_t vfmaq_f32(float32x4_t a, float32x4_t b, float32x4_t c);
float32x4_t vfmsq_f32(float32x4_t a, float32x4_t b, float32x4_t c);
float32x4_t vrndnq_f32(float32x4_t a);
float32x4_t vrsqrteq_f32(float32x4_t a);
float32x4_t vdupq_n_f32(float v);
float32x4_t vcvtq_f32_s32(int32x4_t a);
int32x4_t vcvtq_s32_f32(float32x4_t a);
float32x4_t vreinterpretq_f32_s32(int32x4_t a);
float32x4_t vreinterpretq_f32_u32(uint32x4_t a);
int32x4_t vreinterpretq_s32_f32(float32x4_t a);
uint32x4_t vreinterpretq_u32_f32(float32x4_t a);
int32x4_t vandq_s32(int32x4_t a, int32x4_t b);
int32x4_t vorrq_s32(int32x4_t a, int32x4_t b);
int32x4_t veorq_s32(int32x4_t a, int32x4_t b);
uint32x4_t vmvnq_u32(uint32x4_t a);
uint32x4_t vdupq_n_u32(unsigned int v);
uint32x4_t vcaltq_f32(float32x4_t a, float32x4_t b);
uint32x4_t vceqq_f32(float32x4_t a, float32x4_t b);
uint32x4_t vshlq_n_u32(uint32x4_t a, int n);
uint32x4_t vshrq_n_u32(uint32x4_t a, int n);
int32x4_t vshrq_n_s32(int32x4_t a, int n);
float vaddvq_f32(float32x4_t a);
float vmaxvq_f32(float32x4_t a);
float vminvq_f32(float32x4_t a);
float32x2_t vpadd_f32(float32x2_t a, float32x2_t b);
float32x2_t vpmin_f32(float32x2_t a, float32x2_t b);
void vst1q_f32(float *p, float32x4_t a);
void vst1_f32(float *p, float32x2_t a);
void vst1_lane_f32(float *p, float32x2_t a, int lane);
void qcp_assert(int c);
#endif
