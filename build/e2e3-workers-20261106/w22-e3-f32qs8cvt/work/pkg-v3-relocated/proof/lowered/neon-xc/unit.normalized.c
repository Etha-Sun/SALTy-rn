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
  float32x4_t vscale;
  qcpo_vdupq_n_f32(&vscale, params->scalar.scale);
  int16x8_t voutput_zero_point;
  qcpo_vdupq_n_s16(&voutput_zero_point, params->scalar.output_zero_point);
  for (; batch >= 32 * sizeof(float); batch -= 32 * sizeof(float)) {
    float32x4_t vx0123;
    qcpo_vld1q_f32(&vx0123, input); input += 4;
    float32x4_t vx4567;
    qcpo_vld1q_f32(&vx4567, input); input += 4;
    float32x4_t vx89AB;
    qcpo_vld1q_f32(&vx89AB, input); input += 4;
    float32x4_t vxCDEF;
    qcpo_vld1q_f32(&vxCDEF, input); input += 4;
    float32x4_t vxGHIJ;
    qcpo_vld1q_f32(&vxGHIJ, input); input += 4;
    float32x4_t vxKLMN;
    qcpo_vld1q_f32(&vxKLMN, input); input += 4;
    float32x4_t vxOPQR;
    qcpo_vld1q_f32(&vxOPQR, input); input += 4;
    float32x4_t vxSTUV;
    qcpo_vld1q_f32(&vxSTUV, input); input += 4;
    {
      float32x4_t qcpv_t1;
      qcpo_vmulq_f32(&qcpv_t1, &vx0123, &vscale);
      qcp_copy_float32x4_t(&vx0123, &qcpv_t1);
    }
    {
      float32x4_t qcpv_t2;
      qcpo_vmulq_f32(&qcpv_t2, &vx4567, &vscale);
      qcp_copy_float32x4_t(&vx4567, &qcpv_t2);
    }
    {
      float32x4_t qcpv_t3;
      qcpo_vmulq_f32(&qcpv_t3, &vx89AB, &vscale);
      qcp_copy_float32x4_t(&vx89AB, &qcpv_t3);
    }
    {
      float32x4_t qcpv_t4;
      qcpo_vmulq_f32(&qcpv_t4, &vxCDEF, &vscale);
      qcp_copy_float32x4_t(&vxCDEF, &qcpv_t4);
    }
    {
      float32x4_t qcpv_t5;
      qcpo_vmulq_f32(&qcpv_t5, &vxGHIJ, &vscale);
      qcp_copy_float32x4_t(&vxGHIJ, &qcpv_t5);
    }
    {
      float32x4_t qcpv_t6;
      qcpo_vmulq_f32(&qcpv_t6, &vxKLMN, &vscale);
      qcp_copy_float32x4_t(&vxKLMN, &qcpv_t6);
    }
    {
      float32x4_t qcpv_t7;
      qcpo_vmulq_f32(&qcpv_t7, &vxOPQR, &vscale);
      qcp_copy_float32x4_t(&vxOPQR, &qcpv_t7);
    }
    {
      float32x4_t qcpv_t8;
      qcpo_vmulq_f32(&qcpv_t8, &vxSTUV, &vscale);
      qcp_copy_float32x4_t(&vxSTUV, &qcpv_t8);
    }
    int32x4_t vacc0123;
    qcpo_vcvtnq_s32_f32(&vacc0123, &vx0123);
    int32x4_t vacc4567;
    qcpo_vcvtnq_s32_f32(&vacc4567, &vx4567);
    int32x4_t vacc89AB;
    qcpo_vcvtnq_s32_f32(&vacc89AB, &vx89AB);
    int32x4_t vaccCDEF;
    qcpo_vcvtnq_s32_f32(&vaccCDEF, &vxCDEF);
    int32x4_t vaccGHIJ;
    qcpo_vcvtnq_s32_f32(&vaccGHIJ, &vxGHIJ);
    int32x4_t vaccKLMN;
    qcpo_vcvtnq_s32_f32(&vaccKLMN, &vxKLMN);
    int32x4_t vaccOPQR;
    qcpo_vcvtnq_s32_f32(&vaccOPQR, &vxOPQR);
    int32x4_t vaccSTUV;
    qcpo_vcvtnq_s32_f32(&vaccSTUV, &vxSTUV);
    int16x4_t qcpv_h1;
    qcpo_vqmovn_s32(&qcpv_h1, &vacc0123);
    int16x4_t qcpv_h2;
    qcpo_vqmovn_s32(&qcpv_h2, &vacc4567);
    int16x8_t vacc01234567;
    qcpo_vcombine_s16(&vacc01234567, &qcpv_h1, &qcpv_h2);
    int16x4_t qcpv_h3;
    qcpo_vqmovn_s32(&qcpv_h3, &vacc89AB);
    int16x4_t qcpv_h4;
    qcpo_vqmovn_s32(&qcpv_h4, &vaccCDEF);
    int16x8_t vacc89ABCDEF;
    qcpo_vcombine_s16(&vacc89ABCDEF, &qcpv_h3, &qcpv_h4);
    int16x4_t qcpv_h5;
    qcpo_vqmovn_s32(&qcpv_h5, &vaccGHIJ);
    int16x4_t qcpv_h6;
    qcpo_vqmovn_s32(&qcpv_h6, &vaccKLMN);
    int16x8_t vaccGHIJKLMN;
    qcpo_vcombine_s16(&vaccGHIJKLMN, &qcpv_h5, &qcpv_h6);
    int16x4_t qcpv_h7;
    qcpo_vqmovn_s32(&qcpv_h7, &vaccOPQR);
    int16x4_t qcpv_h8;
    qcpo_vqmovn_s32(&qcpv_h8, &vaccSTUV);
    int16x8_t vaccOPQRSTUV;
    qcpo_vcombine_s16(&vaccOPQRSTUV, &qcpv_h7, &qcpv_h8);
    {
      int16x8_t qcpv_t9;
      qcpo_vqaddq_s16(&qcpv_t9, &vacc01234567, &voutput_zero_point);
      qcp_copy_int16x8_t(&vacc01234567, &qcpv_t9);
    }
    {
      int16x8_t qcpv_t10;
      qcpo_vqaddq_s16(&qcpv_t10, &vacc89ABCDEF, &voutput_zero_point);
      qcp_copy_int16x8_t(&vacc89ABCDEF, &qcpv_t10);
    }
    {
      int16x8_t qcpv_t11;
      qcpo_vqaddq_s16(&qcpv_t11, &vaccGHIJKLMN, &voutput_zero_point);
      qcp_copy_int16x8_t(&vaccGHIJKLMN, &qcpv_t11);
    }
    {
      int16x8_t qcpv_t12;
      qcpo_vqaddq_s16(&qcpv_t12, &vaccOPQRSTUV, &voutput_zero_point);
      qcp_copy_int16x8_t(&vaccOPQRSTUV, &qcpv_t12);
    }
    int8x8_t qcpv_h9;
    qcpo_vqmovn_s16(&qcpv_h9, &vacc01234567);
    int8x8_t qcpv_h10;
    qcpo_vqmovn_s16(&qcpv_h10, &vacc89ABCDEF);
    int8x16_t vy0123456789ABCDEF;
    qcpo_vcombine_s8(&vy0123456789ABCDEF, &qcpv_h9, &qcpv_h10);
    int8x8_t qcpv_h11;
    qcpo_vqmovn_s16(&qcpv_h11, &vaccGHIJKLMN);
    int8x8_t qcpv_h12;
    qcpo_vqmovn_s16(&qcpv_h12, &vaccOPQRSTUV);
    int8x16_t vyGHIJKLMNOPQRSTUV;
    qcpo_vcombine_s8(&vyGHIJKLMNOPQRSTUV, &qcpv_h11, &qcpv_h12);
    qcpo_vst1q_s8(output, &vy0123456789ABCDEF); output += 16;
    qcpo_vst1q_s8(output, &vyGHIJKLMNOPQRSTUV); output += 16;
  }
  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {
    float32x4_t vx_lo;
    qcpo_vld1q_f32(&vx_lo, input); input += 4;
    float32x4_t vx_hi;
    qcpo_vld1q_f32(&vx_hi, input); input += 4;
    {
      float32x4_t qcpv_t13;
      qcpo_vmulq_f32(&qcpv_t13, &vx_lo, &vscale);
      qcp_copy_float32x4_t(&vx_lo, &qcpv_t13);
    }
    {
      float32x4_t qcpv_t14;
      qcpo_vmulq_f32(&qcpv_t14, &vx_hi, &vscale);
      qcp_copy_float32x4_t(&vx_hi, &qcpv_t14);
    }
    int32x4_t vacc_lo;
    qcpo_vcvtnq_s32_f32(&vacc_lo, &vx_lo);
    int32x4_t vacc_hi;
    qcpo_vcvtnq_s32_f32(&vacc_hi, &vx_hi);
    int16x4_t qcpv_h13;
    qcpo_vqmovn_s32(&qcpv_h13, &vacc_lo);
    int16x4_t qcpv_h14;
    qcpo_vqmovn_s32(&qcpv_h14, &vacc_hi);
    int16x8_t vacc;
    qcpo_vcombine_s16(&vacc, &qcpv_h13, &qcpv_h14);
    {
      int16x8_t qcpv_t15;
      qcpo_vqaddq_s16(&qcpv_t15, &vacc, &voutput_zero_point);
      qcp_copy_int16x8_t(&vacc, &qcpv_t15);
    }
    int8x8_t vy;
    qcpo_vqmovn_s16(&vy, &vacc);
    qcpo_vst1_s8(output, &vy); output += 8;
  }
  if (!!(batch != 0)) {
    qcp_assert(batch >= 1 * sizeof(float));
    qcp_assert(batch <= 7 * sizeof(float));
    float32x4_t vx_lo;
    qcpo_vld1q_f32(&vx_lo, input);
    const float* x_hi = (const float*) ((uintptr_t) input + (batch & (4 * sizeof(float))));
    float32x4_t vx_hi;
    qcpo_vld1q_f32(&vx_hi, x_hi);
    {
      float32x4_t qcpv_t16;
      qcpo_vmulq_f32(&qcpv_t16, &vx_lo, &vscale);
      qcp_copy_float32x4_t(&vx_lo, &qcpv_t16);
    }
    {
      float32x4_t qcpv_t17;
      qcpo_vmulq_f32(&qcpv_t17, &vx_hi, &vscale);
      qcp_copy_float32x4_t(&vx_hi, &qcpv_t17);
    }
    int32x4_t vacc_lo;
    qcpo_vcvtnq_s32_f32(&vacc_lo, &vx_lo);
    int32x4_t vacc_hi;
    qcpo_vcvtnq_s32_f32(&vacc_hi, &vx_hi);
    int16x4_t qcpv_h15;
    qcpo_vqmovn_s32(&qcpv_h15, &vacc_lo);
    int16x4_t qcpv_h16;
    qcpo_vqmovn_s32(&qcpv_h16, &vacc_hi);
    int16x8_t vacc;
    qcpo_vcombine_s16(&vacc, &qcpv_h15, &qcpv_h16);
    {
      int16x8_t qcpv_t18;
      qcpo_vqaddq_s16(&qcpv_t18, &vacc, &voutput_zero_point);
      qcp_copy_int16x8_t(&vacc, &qcpv_t18);
    }
    int8x8_t vy;
    qcpo_vqmovn_s16(&vy, &vacc);
    if (batch & (4 * sizeof(float))) {
      uint32x2_t qcpv_h17;
      qcpo_vreinterpret_u32_s8(&qcpv_h17, &vy);
      qcpo_vst1_lane_u32((void*) output, &qcpv_h17, 0); output += 4;
      int8x8_t qcpv_dup1;
      qcp_copy_int8x8_t(&qcpv_dup1, &vy);
      {
        int8x8_t qcpv_t19;
        qcpo_vext_s8(&qcpv_t19, &vy, &qcpv_dup1, 4);
        qcp_copy_int8x8_t(&vy, &qcpv_t19);
      }
    }
    if (batch & (2 * sizeof(float))) {
      uint16x4_t qcpv_h18;
      qcpo_vreinterpret_u16_s8(&qcpv_h18, &vy);
      qcpo_vst1_lane_u16((void*) output, &qcpv_h18, 0); output += 2;
      int8x8_t qcpv_dup2;
      qcp_copy_int8x8_t(&qcpv_dup2, &vy);
      {
        int8x8_t qcpv_t20;
        qcpo_vext_s8(&qcpv_t20, &vy, &qcpv_dup2, 2);
        qcp_copy_int8x8_t(&vy, &qcpv_t20);
      }
    }
    if (batch & (1 * sizeof(float))) {
      qcpo_vst1_lane_s8(output, &vy, 0);
    }
  }
}
