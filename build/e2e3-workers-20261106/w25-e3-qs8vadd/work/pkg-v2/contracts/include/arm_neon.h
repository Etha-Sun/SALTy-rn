#ifndef VEKTO_SHIM_ARM_NEON_H
#define VEKTO_SHIM_ARM_NEON_H
#include <stdint.h>
typedef struct int8x8_t { char s0; char s1; char s2; char s3; char s4; char s5; char s6; char s7; } int8x8_t;
typedef struct int8x16_t { char s0; char s1; char s2; char s3; char s4; char s5; char s6; char s7; char s8; char s9; char s10; char s11; char s12; char s13; char s14; char s15; } int8x16_t;
typedef struct int16x4_t { short s0; short s1; short s2; short s3; } int16x4_t;
typedef struct int16x8_t { short s0; short s1; short s2; short s3; short s4; short s5; short s6; short s7; } int16x8_t;
typedef struct int32x4_t { int s0; int s1; int s2; int s3; } int32x4_t;
typedef struct uint16x4_t { unsigned short s0; unsigned short s1; unsigned short s2; unsigned short s3; } uint16x4_t;
typedef struct uint32x2_t { unsigned int s0; unsigned int s1; } uint32x2_t;
int8x8_t vld1_s8(const int8_t* p);
void vst1_s8(int8_t* p, int8x8_t v);
void vst1q_s8(int8_t* p, int8x16_t v);
void vst1_lane_s8(int8_t* p, int8x8_t v, int lane);
void vst1_lane_u16(void* p, uint16x4_t v, int lane);
void vst1_lane_u32(void* p, uint32x2_t v, int lane);
int8x8_t vdup_n_s8(int8_t v);
int8x16_t vdupq_n_s8(int8_t v);
int16x8_t vdupq_n_s16(int16_t v);
int32x4_t vdupq_n_s32(int32_t v);
int16x8_t vsubl_s8(int8x8_t a, int8x8_t b);
int16x4_t vget_low_s16(int16x8_t a);
int16x4_t vget_high_s16(int16x8_t a);
int8x8_t vget_low_s8(int8x16_t a);
int32x4_t vmovl_s16(int16x4_t a);
int32x4_t vmulq_s32(int32x4_t a, int32x4_t b);
int32x4_t vmlaq_s32(int32x4_t a, int32x4_t b, int32x4_t c);
int32x4_t vrshlq_s32(int32x4_t a, int32x4_t b);
int16x4_t vqmovn_s32(int32x4_t a);
int8x8_t vqmovn_s16(int16x8_t a);
int16x8_t vcombine_s16(int16x4_t a, int16x4_t b);
int8x16_t vcombine_s8(int8x8_t a, int8x8_t b);
int16x8_t vqaddq_s16(int16x8_t a, int16x8_t b);
int8x8_t vmax_s8(int8x8_t a, int8x8_t b);
int8x8_t vmin_s8(int8x8_t a, int8x8_t b);
int8x16_t vmaxq_s8(int8x16_t a, int8x16_t b);
int8x16_t vminq_s8(int8x16_t a, int8x16_t b);
int8x8_t vext_s8(int8x8_t a, int8x8_t b, int n);
uint16x4_t vreinterpret_u16_s8(int8x8_t a);
uint32x2_t vreinterpret_u32_s8(int8x8_t a);
#endif
