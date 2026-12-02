// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-qs8-vcvt/neonv8.c.in
//   Generator: tools/xngen
//
// Copyright 2021 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
/* Vekto C shim of <arm_neon.h> for xnn_f32_qs8_vcvt_ukernel__neonv8_u32 (declaration-only prototypes; the contracts of the
 * vector operations are in contracts/neon/decls.h.in).  Vector types are structs holding an array of lanes: float32x4_t
 * has unsigned int lanes holding the bit pattern of the float lane (QCP-001), uint32x2_t unsigned int lanes, every other integer vector type int lanes holding the signed (or, for
 * uint16x4_t, the unsigned) lane value. */
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef short int16_t;
typedef unsigned short uint16_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
typedef unsigned long long uintptr_t;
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
/* assert(c) is a proof obligation: the condition must hold on every path (same model as the RVV unit; QCP crashes near do-while). */
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34) used by the kernel: values copied from the original (non-GCC-builtin branch). */
/* src/xnnpack/intrinsics-polyfill.h (XNNPACK 867d5a34) only defines compatibility fallbacks for missing intrinsics; none is used by the kernel. */
/* Subset of src/xnnpack/microparams.h (XNNPACK 867d5a34): struct definition copied from the original (line 465). `restrict` is
 * dropped (QCP's C front end has no restrict). */
struct xnn_f32_qs8_cvt_params {
  struct {
    float scale;
    int16_t output_zero_point;
  } scalar;
};
/* src/xnnpack/vcvt.h (XNNPACK 867d5a34) declares the ukernel prototypes; the kernel is defined in the unit itself. */
void xnn_f32_qs8_vcvt_ukernel__neonv8_u32(
    size_t batch,
    const float* input,
    int8_t* output,
    const struct xnn_f32_qs8_cvt_params* params)
{
  qcp_assert(batch != 0);
  qcp_assert(batch % sizeof(float) == 0);
  qcp_assert(input != 0);
  qcp_assert(output != 0);
  const float32x4_t vscale = vdupq_n_f32(params->scalar.scale);
  const int16x8_t voutput_zero_point = vdupq_n_s16(params->scalar.output_zero_point);
  for (; batch >= 32 * sizeof(float); batch -= 32 * sizeof(float)) {
    float32x4_t vx0123 = vld1q_f32(input); input += 4;
    float32x4_t vx4567 = vld1q_f32(input); input += 4;
    float32x4_t vx89AB = vld1q_f32(input); input += 4;
    float32x4_t vxCDEF = vld1q_f32(input); input += 4;
    float32x4_t vxGHIJ = vld1q_f32(input); input += 4;
    float32x4_t vxKLMN = vld1q_f32(input); input += 4;
    float32x4_t vxOPQR = vld1q_f32(input); input += 4;
    float32x4_t vxSTUV = vld1q_f32(input); input += 4;
    vx0123 = vmulq_f32(vx0123, vscale);
    vx4567 = vmulq_f32(vx4567, vscale);
    vx89AB = vmulq_f32(vx89AB, vscale);
    vxCDEF = vmulq_f32(vxCDEF, vscale);
    vxGHIJ = vmulq_f32(vxGHIJ, vscale);
    vxKLMN = vmulq_f32(vxKLMN, vscale);
    vxOPQR = vmulq_f32(vxOPQR, vscale);
    vxSTUV = vmulq_f32(vxSTUV, vscale);
    const int32x4_t vacc0123 = vcvtnq_s32_f32(vx0123);
    const int32x4_t vacc4567 = vcvtnq_s32_f32(vx4567);
    const int32x4_t vacc89AB = vcvtnq_s32_f32(vx89AB);
    const int32x4_t vaccCDEF = vcvtnq_s32_f32(vxCDEF);
    const int32x4_t vaccGHIJ = vcvtnq_s32_f32(vxGHIJ);
    const int32x4_t vaccKLMN = vcvtnq_s32_f32(vxKLMN);
    const int32x4_t vaccOPQR = vcvtnq_s32_f32(vxOPQR);
    const int32x4_t vaccSTUV = vcvtnq_s32_f32(vxSTUV);
    int16x8_t vacc01234567 = vcombine_s16(vqmovn_s32(vacc0123), vqmovn_s32(vacc4567));
    int16x8_t vacc89ABCDEF = vcombine_s16(vqmovn_s32(vacc89AB), vqmovn_s32(vaccCDEF));
    int16x8_t vaccGHIJKLMN = vcombine_s16(vqmovn_s32(vaccGHIJ), vqmovn_s32(vaccKLMN));
    int16x8_t vaccOPQRSTUV = vcombine_s16(vqmovn_s32(vaccOPQR), vqmovn_s32(vaccSTUV));
    vacc01234567 = vqaddq_s16(vacc01234567, voutput_zero_point);
    vacc89ABCDEF = vqaddq_s16(vacc89ABCDEF, voutput_zero_point);
    vaccGHIJKLMN = vqaddq_s16(vaccGHIJKLMN, voutput_zero_point);
    vaccOPQRSTUV = vqaddq_s16(vaccOPQRSTUV, voutput_zero_point);
    int8x16_t vy0123456789ABCDEF = vcombine_s8(vqmovn_s16(vacc01234567), vqmovn_s16(vacc89ABCDEF));
    int8x16_t vyGHIJKLMNOPQRSTUV = vcombine_s8(vqmovn_s16(vaccGHIJKLMN), vqmovn_s16(vaccOPQRSTUV));
    vst1q_s8(output, vy0123456789ABCDEF); output += 16;
    vst1q_s8(output, vyGHIJKLMNOPQRSTUV); output += 16;
  }
  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {
    float32x4_t vx_lo = vld1q_f32(input); input += 4;
    float32x4_t vx_hi = vld1q_f32(input); input += 4;
    vx_lo = vmulq_f32(vx_lo, vscale);
    vx_hi = vmulq_f32(vx_hi, vscale);
    const int32x4_t vacc_lo = vcvtnq_s32_f32(vx_lo);
    const int32x4_t vacc_hi = vcvtnq_s32_f32(vx_hi);
    int16x8_t vacc = vcombine_s16(vqmovn_s32(vacc_lo), vqmovn_s32(vacc_hi));
    vacc = vqaddq_s16(vacc, voutput_zero_point);
    int8x8_t vy = vqmovn_s16(vacc);
    vst1_s8(output, vy); output += 8;
  }
  if (!!(batch != 0)) {
    qcp_assert(batch >= 1 * sizeof(float));
    qcp_assert(batch <= 7 * sizeof(float));
    float32x4_t vx_lo = vld1q_f32(input);
    const float* x_hi = (const float*) ((uintptr_t) input + (batch & (4 * sizeof(float))));
    float32x4_t vx_hi = vld1q_f32(x_hi);
    vx_lo = vmulq_f32(vx_lo, vscale);
    vx_hi = vmulq_f32(vx_hi, vscale);
    const int32x4_t vacc_lo = vcvtnq_s32_f32(vx_lo);
    const int32x4_t vacc_hi = vcvtnq_s32_f32(vx_hi);
    int16x8_t vacc = vcombine_s16(vqmovn_s32(vacc_lo), vqmovn_s32(vacc_hi));
    vacc = vqaddq_s16(vacc, voutput_zero_point);
    int8x8_t vy = vqmovn_s16(vacc);
    if (batch & (4 * sizeof(float))) {
      vst1_lane_u32((void*) output, vreinterpret_u32_s8(vy), 0); output += 4;
      vy = vext_s8(vy, vy, 4);
    }
    if (batch & (2 * sizeof(float))) {
      vst1_lane_u16((void*) output, vreinterpret_u16_s8(vy), 0); output += 2;
      vy = vext_s8(vy, vy, 2);
    }
    if (batch & (1 * sizeof(float))) {
      vst1_lane_s8(output, vy, 0);
    }
  }
}
