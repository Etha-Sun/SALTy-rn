#include "qcp_neon_ptr_ops.h"
static void qcp_assert(int c) { assert(c); }
void test_neon(
    size_t batch,
    const int8_t* input_a,
    const int8_t* input_b,
    int8_t* output,
    const union xnn_qs8_mul_minmax_params* restrict params)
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
  float32x4_t vscale;
  qcpo_vdupq_n_f32(&vscale, params->scalar.scale);
  float32x4_t vmagic_bias;
  qcpo_vdupq_n_f32(&vmagic_bias, 12582912.0f);
  int32x4_t vmagic_bias_less_output_zero_point;
  qcpo_vdupq_n_s32(&vmagic_bias_less_output_zero_point, 0x4B400000 - (int32_t) params->scalar.output_zero_point);
  int8x8_t voutput_min;
  qcpo_vdup_n_s8(&voutput_min, params->scalar.output_min);
  int8x8_t voutput_max;
  qcpo_vdup_n_s8(&voutput_max, params->scalar.output_max);
  for (; batch >= 8 * sizeof(int8_t); batch -= 8 * sizeof(int8_t)) {
    int8x8_t va01234567;
    qcpo_vld1_s8(&va01234567, input_a); input_a += 8;
    int8x8_t vb01234567;
    qcpo_vld1_s8(&vb01234567, input_b); input_b += 8;
    int16x8_t vxa01234567;
    qcpo_vsubl_s8(&vxa01234567, &va01234567, &va_zero_point);
    int16x8_t vxb01234567;
    qcpo_vsubl_s8(&vxb01234567, &vb01234567, &vb_zero_point);
    int16x4_t qcpv_h1;
    qcpo_vget_low_s16(&qcpv_h1, &vxa01234567);
    int16x4_t qcpv_h2;
    qcpo_vget_low_s16(&qcpv_h2, &vxb01234567);
    int32x4_t vacc0123;
    qcpo_vmull_s16(&vacc0123, &qcpv_h1, &qcpv_h2);
    int16x4_t qcpv_h3;
    qcpo_vget_high_s16(&qcpv_h3, &vxa01234567);
    int16x4_t qcpv_h4;
    qcpo_vget_high_s16(&qcpv_h4, &vxb01234567);
    int32x4_t vacc4567;
    qcpo_vmull_s16(&vacc4567, &qcpv_h3, &qcpv_h4);
    float32x4_t vfpacc0123;
    qcpo_vcvtq_f32_s32(&vfpacc0123, &vacc0123);
    float32x4_t vfpacc4567;
    qcpo_vcvtq_f32_s32(&vfpacc4567, &vacc4567);
    {
      float32x4_t qcpv_t1;
      qcpo_vmulq_f32(&qcpv_t1, &vfpacc0123, &vscale);
      qcp_copy_float32x4_t(&vfpacc0123, &qcpv_t1);
    }
    {
      float32x4_t qcpv_t2;
      qcpo_vmulq_f32(&qcpv_t2, &vfpacc4567, &vscale);
      qcp_copy_float32x4_t(&vfpacc4567, &qcpv_t2);
    }
    float32x4_t qcpv_h5;
    qcpo_vaddq_f32(&qcpv_h5, &vfpacc0123, &vmagic_bias);
    qcpo_vreinterpretq_s32_f32(&vacc0123, &qcpv_h5);
    float32x4_t qcpv_h6;
    qcpo_vaddq_f32(&qcpv_h6, &vfpacc4567, &vmagic_bias);
    qcpo_vreinterpretq_s32_f32(&vacc4567, &qcpv_h6);
    {
      int32x4_t qcpv_t3;
      qcpo_vqsubq_s32(&qcpv_t3, &vacc0123, &vmagic_bias_less_output_zero_point);
      qcp_copy_int32x4_t(&vacc0123, &qcpv_t3);
    }
    {
      int32x4_t qcpv_t4;
      qcpo_vqsubq_s32(&qcpv_t4, &vacc4567, &vmagic_bias_less_output_zero_point);
      qcp_copy_int32x4_t(&vacc4567, &qcpv_t4);
    }
      int16x4_t qcpv_h7;
      qcpo_vqmovn_s32(&qcpv_h7, &vacc0123);
      int16x8_t vacc01234567;
      qcpo_vqmovn_high_s32(&vacc01234567, &qcpv_h7, &vacc4567);
      int8x8_t vout01234567;
      qcpo_vqmovn_s16(&vout01234567, &vacc01234567);
    {
      int8x8_t qcpv_t5;
      qcpo_vmax_s8(&qcpv_t5, &vout01234567, &voutput_min);
      qcp_copy_int8x8_t(&vout01234567, &qcpv_t5);
    }
    {
      int8x8_t qcpv_t6;
      qcpo_vmin_s8(&qcpv_t6, &vout01234567, &voutput_max);
      qcp_copy_int8x8_t(&vout01234567, &qcpv_t6);
    }
    qcpo_vst1_s8(output, &vout01234567); output += 8;
  }
  if (batch != 0) {
    {
      int8x8_t va01234567;
      qcpo_vld1_s8(&va01234567, input_a);
      int8x8_t vb01234567;
      qcpo_vld1_s8(&vb01234567, input_b);
      int16x8_t vxa01234567;
      qcpo_vsubl_s8(&vxa01234567, &va01234567, &va_zero_point);
      int16x8_t vxb01234567;
      qcpo_vsubl_s8(&vxb01234567, &vb01234567, &vb_zero_point);
      int16x4_t qcpv_h8;
      qcpo_vget_low_s16(&qcpv_h8, &vxa01234567);
      int16x4_t qcpv_h9;
      qcpo_vget_low_s16(&qcpv_h9, &vxb01234567);
      int32x4_t vacc0123;
      qcpo_vmull_s16(&vacc0123, &qcpv_h8, &qcpv_h9);
      int16x4_t qcpv_h10;
      qcpo_vget_high_s16(&qcpv_h10, &vxa01234567);
      int16x4_t qcpv_h11;
      qcpo_vget_high_s16(&qcpv_h11, &vxb01234567);
      int32x4_t vacc4567;
      qcpo_vmull_s16(&vacc4567, &qcpv_h10, &qcpv_h11);
      float32x4_t vfpacc0123;
      qcpo_vcvtq_f32_s32(&vfpacc0123, &vacc0123);
      float32x4_t vfpacc4567;
      qcpo_vcvtq_f32_s32(&vfpacc4567, &vacc4567);
      {
        float32x4_t qcpv_t7;
        qcpo_vmulq_f32(&qcpv_t7, &vfpacc0123, &vscale);
        qcp_copy_float32x4_t(&vfpacc0123, &qcpv_t7);
      }
      {
        float32x4_t qcpv_t8;
        qcpo_vmulq_f32(&qcpv_t8, &vfpacc4567, &vscale);
        qcp_copy_float32x4_t(&vfpacc4567, &qcpv_t8);
      }
      float32x4_t qcpv_h12;
      qcpo_vaddq_f32(&qcpv_h12, &vfpacc0123, &vmagic_bias);
      qcpo_vreinterpretq_s32_f32(&vacc0123, &qcpv_h12);
      float32x4_t qcpv_h13;
      qcpo_vaddq_f32(&qcpv_h13, &vfpacc4567, &vmagic_bias);
      qcpo_vreinterpretq_s32_f32(&vacc4567, &qcpv_h13);
      {
        int32x4_t qcpv_t9;
        qcpo_vqsubq_s32(&qcpv_t9, &vacc0123, &vmagic_bias_less_output_zero_point);
        qcp_copy_int32x4_t(&vacc0123, &qcpv_t9);
      }
      {
        int32x4_t qcpv_t10;
        qcpo_vqsubq_s32(&qcpv_t10, &vacc4567, &vmagic_bias_less_output_zero_point);
        qcp_copy_int32x4_t(&vacc4567, &qcpv_t10);
      }
        int16x4_t qcpv_h14;
        qcpo_vqmovn_s32(&qcpv_h14, &vacc0123);
        int16x8_t vacc01234567;
        qcpo_vqmovn_high_s32(&vacc01234567, &qcpv_h14, &vacc4567);
      int8x8_t vout01234567;
      qcpo_vqmovn_s16(&vout01234567, &vacc01234567);
      {
        int8x8_t qcpv_t11;
        qcpo_vmax_s8(&qcpv_t11, &vout01234567, &voutput_min);
        qcp_copy_int8x8_t(&vout01234567, &qcpv_t11);
      }
      {
        int8x8_t qcpv_t12;
        qcpo_vmin_s8(&qcpv_t12, &vout01234567, &voutput_max);
        qcp_copy_int8x8_t(&vout01234567, &qcpv_t12);
      }
      if (batch & (4 * sizeof(int8_t))) {
        uint32x2_t qcpv_h15;
        qcpo_vreinterpret_u32_s8(&qcpv_h15, &vout01234567);
        qcpo_vst1_lane_u32((void*) output, &qcpv_h15, 0); output += 4;
        int8x8_t qcpv_dup1;
        qcp_copy_int8x8_t(&qcpv_dup1, &vout01234567);
        {
          int8x8_t qcpv_t13;
          qcpo_vext_s8(&qcpv_t13, &vout01234567, &qcpv_dup1, 4);
          qcp_copy_int8x8_t(&vout01234567, &qcpv_t13);
        }
      }
      if (batch & (2 * sizeof(int8_t))) {
        uint16x4_t qcpv_h16;
        qcpo_vreinterpret_u16_s8(&qcpv_h16, &vout01234567);
        qcpo_vst1_lane_u16((void*) output, &qcpv_h16, 0); output += 2;
        int8x8_t qcpv_dup2;
        qcp_copy_int8x8_t(&qcpv_dup2, &vout01234567);
        {
          int8x8_t qcpv_t14;
          qcpo_vext_s8(&qcpv_t14, &vout01234567, &qcpv_dup2, 2);
          qcp_copy_int8x8_t(&vout01234567, &qcpv_t14);
        }
      }
      if (batch & (1 * sizeof(int8_t))) {
        qcpo_vst1_lane_s8(output, &vout01234567, 0);
      }
    }
  }
}
