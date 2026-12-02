#ifndef VEKTO_SHIM_ARM_NEON_H
#define VEKTO_SHIM_ARM_NEON_H
/* Vekto C shim of <arm_neon.h> for xnn_f32_qs8_vcvt_ukernel__neonv8_u32 (declaration-only prototypes; the contracts of the
 * vector operations are in contracts/neon/decls.h.in).  Vector types are structs holding an array of lanes: float32x4_t
 * has unsigned int lanes holding the bit pattern of the float lane (QCP-001), uint32x2_t unsigned int lanes, every other integer vector type int lanes holding the signed (or, for
 * uint16x4_t, the unsigned) lane value. */
#include <stddef.h>
#include <stdint.h>
typedef struct float32x4_t { unsigned int s[4]; } float32x4_t;
typedef struct int32x4_t { int s[4]; } int32x4_t;
typedef struct int16x4_t { int s[4]; } int16x4_t;
typedef struct int16x8_t { int s[8]; } int16x8_t;
typedef struct int8x8_t { int s[8]; } int8x8_t;
typedef struct int8x16_t { int s[16]; } int8x16_t;
typedef struct uint32x2_t { unsigned int s[2]; } uint32x2_t;
typedef struct uint16x4_t { int s[4]; } uint16x4_t;

float32x4_t vld1q_f32(const float *p);
float32x4_t vdupq_n_f32(float v);
int16x8_t vdupq_n_s16(int16_t v);
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b);
int32x4_t vcvtnq_s32_f32(float32x4_t a);
int16x4_t vqmovn_s32(int32x4_t a);
int16x8_t vcombine_s16(int16x4_t a, int16x4_t b);
int16x8_t vqaddq_s16(int16x8_t a, int16x8_t b);
int8x8_t vqmovn_s16(int16x8_t a);
int8x16_t vcombine_s8(int8x8_t a, int8x8_t b);
int8x8_t vext_s8(int8x8_t a, int8x8_t b, int n);
uint32x2_t vreinterpret_u32_s8(int8x8_t a);
uint16x4_t vreinterpret_u16_s8(int8x8_t a);

void vst1q_s8(int8_t *p, int8x16_t a);
void vst1_s8(int8_t *p, int8x8_t a);
void vst1_lane_s8(int8_t *p, int8x8_t a, int lane);
void vst1_lane_u16(void *p, uint16x4_t a, int lane);
void vst1_lane_u32(void *p, uint32x2_t a, int lane);
#endif
