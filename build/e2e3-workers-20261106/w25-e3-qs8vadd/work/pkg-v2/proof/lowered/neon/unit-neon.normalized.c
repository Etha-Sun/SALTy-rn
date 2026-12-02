// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/qs8-vadd/neon.c.in
//   Generator: tools/xngen
//
// Copyright 2020 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef short int16_t;
typedef unsigned short uint16_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
typedef unsigned long long uintptr_t;
typedef struct int8x8_t { char s0; char s1; char s2; char s3; char s4; char s5; char s6; char s7; } int8x8_t;
typedef struct int8x16_t { char s0; char s1; char s2; char s3; char s4; char s5; char s6; char s7; char s8; char s9; char s10; char s11; char s12; char s13; char s14; char s15; } int8x16_t;
typedef struct int16x4_t { short s0; short s1; short s2; short s3; } int16x4_t;
typedef struct int16x8_t { short s0; short s1; short s2; short s3; short s4; short s5; short s6; short s7; } int16x8_t;
typedef struct int32x4_t { int s0; int s1; int s2; int s3; } int32x4_t;
typedef struct uint16x4_t { unsigned short s0; unsigned short s1; unsigned short s2; unsigned short s3; } uint16x4_t;
typedef struct uint32x2_t { unsigned int s0; unsigned int s1; } uint32x2_t;






























void qcp_assert(int condition)
/*@ Require condition != 0 && emp
    Ensure emp */;
typedef unsigned long long size_t;
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34) used by the kernels: values copied from the original. */
struct xnn_qs8_add_minmax_params {
  struct {
    int8_t a_zero_point;
    int8_t b_zero_point;
    int32_t bias;
    int32_t a_multiplier;
    int32_t b_multiplier;
    int32_t shift;
    int16_t output_zero_point;
    int8_t output_min;
    int8_t output_max;
  } scalar;
};
void xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32(
    size_t batch,
    const int8_t* input_a,
    const int8_t* input_b,
    int8_t* output,
    const struct xnn_qs8_add_minmax_params* restrict params)
{
  qcp_assert(batch != 0);
  qcp_assert(batch % sizeof(int8_t) == 0);
  qcp_assert(input_a != ((void*)0));
  qcp_assert(input_b != ((void*)0));
  qcp_assert(output != ((void*)0));
  int8x8_t va_zero_point;
  qcpo_vdup_n_s8(&va_zero_point, params->scalar.a_zero_point);
  int8x8_t vb_zero_point;
  qcpo_vdup_n_s8(&vb_zero_point, params->scalar.b_zero_point);
  int32x4_t va_multiplier;
  qcpo_vdupq_n_s32(&va_multiplier, params->scalar.a_multiplier);
  int32x4_t vb_multiplier;
  qcpo_vdupq_n_s32(&vb_multiplier, params->scalar.b_multiplier);
  int32x4_t vright_shift;
  qcpo_vdupq_n_s32(&vright_shift, -params->scalar.shift);
  int16x8_t voutput_zero_point;
  qcpo_vdupq_n_s16(&voutput_zero_point, params->scalar.output_zero_point);
  int8x16_t voutput_min;
  qcpo_vdupq_n_s8(&voutput_min, params->scalar.output_min);
  int8x16_t voutput_max;
  qcpo_vdupq_n_s8(&voutput_max, params->scalar.output_max);
  for (; batch >= 32 * sizeof(int8_t); batch -= 32 * sizeof(int8_t)) {
    int8x8_t va01234567;
    qcpo_vld1_s8(&va01234567, input_a); input_a += 8;
    int8x8_t vb01234567;
    qcpo_vld1_s8(&vb01234567, input_b); input_b += 8;
    int8x8_t va89ABCDEF;
    qcpo_vld1_s8(&va89ABCDEF, input_a); input_a += 8;
    int8x8_t vb89ABCDEF;
    qcpo_vld1_s8(&vb89ABCDEF, input_b); input_b += 8;
    int8x8_t vaGHIJKLMN;
    qcpo_vld1_s8(&vaGHIJKLMN, input_a); input_a += 8;
    int8x8_t vbGHIJKLMN;
    qcpo_vld1_s8(&vbGHIJKLMN, input_b); input_b += 8;
    int8x8_t vaOPQRSTUV;
    qcpo_vld1_s8(&vaOPQRSTUV, input_a); input_a += 8;
    int8x8_t vbOPQRSTUV;
    qcpo_vld1_s8(&vbOPQRSTUV, input_b); input_b += 8;
    int16x8_t vxa01234567;
    qcpo_vsubl_s8(&vxa01234567, &va01234567, &va_zero_point);
    int16x8_t vxb01234567;
    qcpo_vsubl_s8(&vxb01234567, &vb01234567, &vb_zero_point);
    int16x8_t vxa89ABCDEF;
    qcpo_vsubl_s8(&vxa89ABCDEF, &va89ABCDEF, &va_zero_point);
    int16x8_t vxb89ABCDEF;
    qcpo_vsubl_s8(&vxb89ABCDEF, &vb89ABCDEF, &vb_zero_point);
    int16x8_t vxaGHIJKLMN;
    qcpo_vsubl_s8(&vxaGHIJKLMN, &vaGHIJKLMN, &va_zero_point);
    int16x8_t vxbGHIJKLMN;
    qcpo_vsubl_s8(&vxbGHIJKLMN, &vbGHIJKLMN, &vb_zero_point);
    int16x8_t vxaOPQRSTUV;
    qcpo_vsubl_s8(&vxaOPQRSTUV, &vaOPQRSTUV, &va_zero_point);
    int16x8_t vxbOPQRSTUV;
    qcpo_vsubl_s8(&vxbOPQRSTUV, &vbOPQRSTUV, &vb_zero_point);
    int16x4_t qcpv_h1;
    qcpo_vget_low_s16(&qcpv_h1, &vxa01234567);
    int32x4_t qcpv_h2;
    qcpo_vmovl_s16(&qcpv_h2, &qcpv_h1);
    int32x4_t vacc0123;
    qcpo_vmulq_s32(&vacc0123, &qcpv_h2, &va_multiplier);
    int16x4_t qcpv_h3;
    qcpo_vget_high_s16(&qcpv_h3, &vxa01234567);
    int32x4_t qcpv_h4;
    qcpo_vmovl_s16(&qcpv_h4, &qcpv_h3);
    int32x4_t vacc4567;
    qcpo_vmulq_s32(&vacc4567, &qcpv_h4, &va_multiplier);
    int16x4_t qcpv_h5;
    qcpo_vget_low_s16(&qcpv_h5, &vxa89ABCDEF);
    int32x4_t qcpv_h6;
    qcpo_vmovl_s16(&qcpv_h6, &qcpv_h5);
    int32x4_t vacc89AB;
    qcpo_vmulq_s32(&vacc89AB, &qcpv_h6, &va_multiplier);
    int16x4_t qcpv_h7;
    qcpo_vget_high_s16(&qcpv_h7, &vxa89ABCDEF);
    int32x4_t qcpv_h8;
    qcpo_vmovl_s16(&qcpv_h8, &qcpv_h7);
    int32x4_t vaccCDEF;
    qcpo_vmulq_s32(&vaccCDEF, &qcpv_h8, &va_multiplier);
    int16x4_t qcpv_h9;
    qcpo_vget_low_s16(&qcpv_h9, &vxaGHIJKLMN);
    int32x4_t qcpv_h10;
    qcpo_vmovl_s16(&qcpv_h10, &qcpv_h9);
    int32x4_t vaccGHIJ;
    qcpo_vmulq_s32(&vaccGHIJ, &qcpv_h10, &va_multiplier);
    int16x4_t qcpv_h11;
    qcpo_vget_high_s16(&qcpv_h11, &vxaGHIJKLMN);
    int32x4_t qcpv_h12;
    qcpo_vmovl_s16(&qcpv_h12, &qcpv_h11);
    int32x4_t vaccKLMN;
    qcpo_vmulq_s32(&vaccKLMN, &qcpv_h12, &va_multiplier);
    int16x4_t qcpv_h13;
    qcpo_vget_low_s16(&qcpv_h13, &vxaOPQRSTUV);
    int32x4_t qcpv_h14;
    qcpo_vmovl_s16(&qcpv_h14, &qcpv_h13);
    int32x4_t vaccOPQR;
    qcpo_vmulq_s32(&vaccOPQR, &qcpv_h14, &va_multiplier);
    int16x4_t qcpv_h15;
    qcpo_vget_high_s16(&qcpv_h15, &vxaOPQRSTUV);
    int32x4_t qcpv_h16;
    qcpo_vmovl_s16(&qcpv_h16, &qcpv_h15);
    int32x4_t vaccSTUV;
    qcpo_vmulq_s32(&vaccSTUV, &qcpv_h16, &va_multiplier);
    int16x4_t qcpv_h17;
    qcpo_vget_low_s16(&qcpv_h17, &vxb01234567);
    int32x4_t qcpv_h18;
    qcpo_vmovl_s16(&qcpv_h18, &qcpv_h17);
    {
      int32x4_t qcpv_t1;
      qcpo_vmlaq_s32(&qcpv_t1, &vacc0123, &qcpv_h18, &vb_multiplier);
      qcp_copy_int32x4_t(&vacc0123, &qcpv_t1);
    }
    int16x4_t qcpv_h19;
    qcpo_vget_high_s16(&qcpv_h19, &vxb01234567);
    int32x4_t qcpv_h20;
    qcpo_vmovl_s16(&qcpv_h20, &qcpv_h19);
    {
      int32x4_t qcpv_t2;
      qcpo_vmlaq_s32(&qcpv_t2, &vacc4567, &qcpv_h20, &vb_multiplier);
      qcp_copy_int32x4_t(&vacc4567, &qcpv_t2);
    }
    int16x4_t qcpv_h21;
    qcpo_vget_low_s16(&qcpv_h21, &vxb89ABCDEF);
    int32x4_t qcpv_h22;
    qcpo_vmovl_s16(&qcpv_h22, &qcpv_h21);
    {
      int32x4_t qcpv_t3;
      qcpo_vmlaq_s32(&qcpv_t3, &vacc89AB, &qcpv_h22, &vb_multiplier);
      qcp_copy_int32x4_t(&vacc89AB, &qcpv_t3);
    }
    int16x4_t qcpv_h23;
    qcpo_vget_high_s16(&qcpv_h23, &vxb89ABCDEF);
    int32x4_t qcpv_h24;
    qcpo_vmovl_s16(&qcpv_h24, &qcpv_h23);
    {
      int32x4_t qcpv_t4;
      qcpo_vmlaq_s32(&qcpv_t4, &vaccCDEF, &qcpv_h24, &vb_multiplier);
      qcp_copy_int32x4_t(&vaccCDEF, &qcpv_t4);
    }
    int16x4_t qcpv_h25;
    qcpo_vget_low_s16(&qcpv_h25, &vxbGHIJKLMN);
    int32x4_t qcpv_h26;
    qcpo_vmovl_s16(&qcpv_h26, &qcpv_h25);
    {
      int32x4_t qcpv_t5;
      qcpo_vmlaq_s32(&qcpv_t5, &vaccGHIJ, &qcpv_h26, &vb_multiplier);
      qcp_copy_int32x4_t(&vaccGHIJ, &qcpv_t5);
    }
    int16x4_t qcpv_h27;
    qcpo_vget_high_s16(&qcpv_h27, &vxbGHIJKLMN);
    int32x4_t qcpv_h28;
    qcpo_vmovl_s16(&qcpv_h28, &qcpv_h27);
    {
      int32x4_t qcpv_t6;
      qcpo_vmlaq_s32(&qcpv_t6, &vaccKLMN, &qcpv_h28, &vb_multiplier);
      qcp_copy_int32x4_t(&vaccKLMN, &qcpv_t6);
    }
    int16x4_t qcpv_h29;
    qcpo_vget_low_s16(&qcpv_h29, &vxbOPQRSTUV);
    int32x4_t qcpv_h30;
    qcpo_vmovl_s16(&qcpv_h30, &qcpv_h29);
    {
      int32x4_t qcpv_t7;
      qcpo_vmlaq_s32(&qcpv_t7, &vaccOPQR, &qcpv_h30, &vb_multiplier);
      qcp_copy_int32x4_t(&vaccOPQR, &qcpv_t7);
    }
    int16x4_t qcpv_h31;
    qcpo_vget_high_s16(&qcpv_h31, &vxbOPQRSTUV);
    int32x4_t qcpv_h32;
    qcpo_vmovl_s16(&qcpv_h32, &qcpv_h31);
    {
      int32x4_t qcpv_t8;
      qcpo_vmlaq_s32(&qcpv_t8, &vaccSTUV, &qcpv_h32, &vb_multiplier);
      qcp_copy_int32x4_t(&vaccSTUV, &qcpv_t8);
    }
    {
      int32x4_t qcpv_t9;
      qcpo_vrshlq_s32(&qcpv_t9, &vacc0123, &vright_shift);
      qcp_copy_int32x4_t(&vacc0123, &qcpv_t9);
    }
    {
      int32x4_t qcpv_t10;
      qcpo_vrshlq_s32(&qcpv_t10, &vacc4567, &vright_shift);
      qcp_copy_int32x4_t(&vacc4567, &qcpv_t10);
    }
    {
      int32x4_t qcpv_t11;
      qcpo_vrshlq_s32(&qcpv_t11, &vacc89AB, &vright_shift);
      qcp_copy_int32x4_t(&vacc89AB, &qcpv_t11);
    }
    {
      int32x4_t qcpv_t12;
      qcpo_vrshlq_s32(&qcpv_t12, &vaccCDEF, &vright_shift);
      qcp_copy_int32x4_t(&vaccCDEF, &qcpv_t12);
    }
    {
      int32x4_t qcpv_t13;
      qcpo_vrshlq_s32(&qcpv_t13, &vaccGHIJ, &vright_shift);
      qcp_copy_int32x4_t(&vaccGHIJ, &qcpv_t13);
    }
    {
      int32x4_t qcpv_t14;
      qcpo_vrshlq_s32(&qcpv_t14, &vaccKLMN, &vright_shift);
      qcp_copy_int32x4_t(&vaccKLMN, &qcpv_t14);
    }
    {
      int32x4_t qcpv_t15;
      qcpo_vrshlq_s32(&qcpv_t15, &vaccOPQR, &vright_shift);
      qcp_copy_int32x4_t(&vaccOPQR, &qcpv_t15);
    }
    {
      int32x4_t qcpv_t16;
      qcpo_vrshlq_s32(&qcpv_t16, &vaccSTUV, &vright_shift);
      qcp_copy_int32x4_t(&vaccSTUV, &qcpv_t16);
    }
    int16x4_t qcpv_h33;
    qcpo_vqmovn_s32(&qcpv_h33, &vacc0123);
    int16x4_t qcpv_h34;
    qcpo_vqmovn_s32(&qcpv_h34, &vacc4567);
    int16x8_t qcpv_h35;
    qcpo_vcombine_s16(&qcpv_h35, &qcpv_h33, &qcpv_h34);
    int16x8_t vacc01234567;
    qcpo_vqaddq_s16(&vacc01234567, &qcpv_h35, &voutput_zero_point);
    int16x4_t qcpv_h36;
    qcpo_vqmovn_s32(&qcpv_h36, &vacc89AB);
    int16x4_t qcpv_h37;
    qcpo_vqmovn_s32(&qcpv_h37, &vaccCDEF);
    int16x8_t qcpv_h38;
    qcpo_vcombine_s16(&qcpv_h38, &qcpv_h36, &qcpv_h37);
    int16x8_t vacc89ABCDEF;
    qcpo_vqaddq_s16(&vacc89ABCDEF, &qcpv_h38, &voutput_zero_point);
    int16x4_t qcpv_h39;
    qcpo_vqmovn_s32(&qcpv_h39, &vaccGHIJ);
    int16x4_t qcpv_h40;
    qcpo_vqmovn_s32(&qcpv_h40, &vaccKLMN);
    int16x8_t qcpv_h41;
    qcpo_vcombine_s16(&qcpv_h41, &qcpv_h39, &qcpv_h40);
    int16x8_t vaccGHIJKLMN;
    qcpo_vqaddq_s16(&vaccGHIJKLMN, &qcpv_h41, &voutput_zero_point);
    int16x4_t qcpv_h42;
    qcpo_vqmovn_s32(&qcpv_h42, &vaccOPQR);
    int16x4_t qcpv_h43;
    qcpo_vqmovn_s32(&qcpv_h43, &vaccSTUV);
    int16x8_t qcpv_h44;
    qcpo_vcombine_s16(&qcpv_h44, &qcpv_h42, &qcpv_h43);
    int16x8_t vaccOPQRSTUV;
    qcpo_vqaddq_s16(&vaccOPQRSTUV, &qcpv_h44, &voutput_zero_point);
    int8x8_t qcpv_h45;
    qcpo_vqmovn_s16(&qcpv_h45, &vacc01234567);
    int8x8_t qcpv_h46;
    qcpo_vqmovn_s16(&qcpv_h46, &vacc89ABCDEF);
    int8x16_t vout0123456789ABCDEF;
    qcpo_vcombine_s8(&vout0123456789ABCDEF, &qcpv_h45, &qcpv_h46);
    int8x8_t qcpv_h47;
    qcpo_vqmovn_s16(&qcpv_h47, &vaccGHIJKLMN);
    int8x8_t qcpv_h48;
    qcpo_vqmovn_s16(&qcpv_h48, &vaccOPQRSTUV);
    int8x16_t voutGHIJKLMNOPQRSTUV;
    qcpo_vcombine_s8(&voutGHIJKLMNOPQRSTUV, &qcpv_h47, &qcpv_h48);
    {
      int8x16_t qcpv_t17;
      qcpo_vmaxq_s8(&qcpv_t17, &vout0123456789ABCDEF, &voutput_min);
      qcp_copy_int8x16_t(&vout0123456789ABCDEF, &qcpv_t17);
    }
    {
      int8x16_t qcpv_t18;
      qcpo_vmaxq_s8(&qcpv_t18, &voutGHIJKLMNOPQRSTUV, &voutput_min);
      qcp_copy_int8x16_t(&voutGHIJKLMNOPQRSTUV, &qcpv_t18);
    }
    {
      int8x16_t qcpv_t19;
      qcpo_vminq_s8(&qcpv_t19, &vout0123456789ABCDEF, &voutput_max);
      qcp_copy_int8x16_t(&vout0123456789ABCDEF, &qcpv_t19);
    }
    {
      int8x16_t qcpv_t20;
      qcpo_vminq_s8(&qcpv_t20, &voutGHIJKLMNOPQRSTUV, &voutput_max);
      qcp_copy_int8x16_t(&voutGHIJKLMNOPQRSTUV, &qcpv_t20);
    }
    qcpo_vst1q_s8(output, &vout0123456789ABCDEF); output += 16;
    qcpo_vst1q_s8(output, &voutGHIJKLMNOPQRSTUV); output += 16;
  }
  if (!!(batch != 0)) {
    do {
      int8x8_t va01234567;
      qcpo_vld1_s8(&va01234567, input_a); input_a += 8;
      int8x8_t vb01234567;
      qcpo_vld1_s8(&vb01234567, input_b); input_b += 8;
      int16x8_t vxa01234567;
      qcpo_vsubl_s8(&vxa01234567, &va01234567, &va_zero_point);
      int16x8_t vxb01234567;
      qcpo_vsubl_s8(&vxb01234567, &vb01234567, &vb_zero_point);
      int16x4_t qcpv_h49;
      qcpo_vget_low_s16(&qcpv_h49, &vxa01234567);
      int32x4_t qcpv_h50;
      qcpo_vmovl_s16(&qcpv_h50, &qcpv_h49);
      int32x4_t vacc0123;
      qcpo_vmulq_s32(&vacc0123, &qcpv_h50, &va_multiplier);
      int16x4_t qcpv_h51;
      qcpo_vget_high_s16(&qcpv_h51, &vxa01234567);
      int32x4_t qcpv_h52;
      qcpo_vmovl_s16(&qcpv_h52, &qcpv_h51);
      int32x4_t vacc4567;
      qcpo_vmulq_s32(&vacc4567, &qcpv_h52, &va_multiplier);
      int16x4_t qcpv_h53;
      qcpo_vget_low_s16(&qcpv_h53, &vxb01234567);
      int32x4_t qcpv_h54;
      qcpo_vmovl_s16(&qcpv_h54, &qcpv_h53);
      {
        int32x4_t qcpv_t21;
        qcpo_vmlaq_s32(&qcpv_t21, &vacc0123, &qcpv_h54, &vb_multiplier);
        qcp_copy_int32x4_t(&vacc0123, &qcpv_t21);
      }
      int16x4_t qcpv_h55;
      qcpo_vget_high_s16(&qcpv_h55, &vxb01234567);
      int32x4_t qcpv_h56;
      qcpo_vmovl_s16(&qcpv_h56, &qcpv_h55);
      {
        int32x4_t qcpv_t22;
        qcpo_vmlaq_s32(&qcpv_t22, &vacc4567, &qcpv_h56, &vb_multiplier);
        qcp_copy_int32x4_t(&vacc4567, &qcpv_t22);
      }
      {
        int32x4_t qcpv_t23;
        qcpo_vrshlq_s32(&qcpv_t23, &vacc0123, &vright_shift);
        qcp_copy_int32x4_t(&vacc0123, &qcpv_t23);
      }
      {
        int32x4_t qcpv_t24;
        qcpo_vrshlq_s32(&qcpv_t24, &vacc4567, &vright_shift);
        qcp_copy_int32x4_t(&vacc4567, &qcpv_t24);
      }
      int16x4_t qcpv_h57;
      qcpo_vqmovn_s32(&qcpv_h57, &vacc0123);
      int16x4_t qcpv_h58;
      qcpo_vqmovn_s32(&qcpv_h58, &vacc4567);
      int16x8_t qcpv_h59;
      qcpo_vcombine_s16(&qcpv_h59, &qcpv_h57, &qcpv_h58);
      int16x8_t vacc01234567;
      qcpo_vqaddq_s16(&vacc01234567, &qcpv_h59, &voutput_zero_point);
      int8x8_t vout01234567;
      qcpo_vqmovn_s16(&vout01234567, &vacc01234567);
      int8x8_t qcpv_h60;
      qcpo_vget_low_s8(&qcpv_h60, &voutput_min);
      {
        int8x8_t qcpv_t25;
        qcpo_vmax_s8(&qcpv_t25, &vout01234567, &qcpv_h60);
        qcp_copy_int8x8_t(&vout01234567, &qcpv_t25);
      }
      int8x8_t qcpv_h61;
      qcpo_vget_low_s8(&qcpv_h61, &voutput_max);
      {
        int8x8_t qcpv_t26;
        qcpo_vmin_s8(&qcpv_t26, &vout01234567, &qcpv_h61);
        qcp_copy_int8x8_t(&vout01234567, &qcpv_t26);
      }
      if (!!(batch >= (8 * sizeof(int8_t)))) {
        qcpo_vst1_s8(output, &vout01234567); output += 8;
        batch -= 8 * sizeof(int8_t);
      } else {
        if (batch & (4 * sizeof(int8_t))) {
          uint32x2_t qcpv_h62;
          qcpo_vreinterpret_u32_s8(&qcpv_h62, &vout01234567);
          qcpo_vst1_lane_u32((void*) output, &qcpv_h62, 0); output += 4;
          int8x8_t qcpv_dup1;
          qcp_copy_int8x8_t(&qcpv_dup1, &vout01234567);
          {
            int8x8_t qcpv_t27;
            qcpo_vext_s8(&qcpv_t27, &vout01234567, &qcpv_dup1, 4);
            qcp_copy_int8x8_t(&vout01234567, &qcpv_t27);
          }
        }
        if (batch & (2 * sizeof(int8_t))) {
          uint16x4_t qcpv_h63;
          qcpo_vreinterpret_u16_s8(&qcpv_h63, &vout01234567);
          qcpo_vst1_lane_u16((void*) output, &qcpv_h63, 0); output += 2;
          int8x8_t qcpv_dup2;
          qcp_copy_int8x8_t(&qcpv_dup2, &vout01234567);
          {
            int8x8_t qcpv_t28;
            qcpo_vext_s8(&qcpv_t28, &vout01234567, &qcpv_dup2, 2);
            qcp_copy_int8x8_t(&vout01234567, &qcpv_t28);
          }
        }
        if (batch & (1 * sizeof(int8_t))) {
          qcpo_vst1_lane_s8(output, &vout01234567, 0);
        }
        batch = 0;
      }
    } while (batch != 0);
  }
}
