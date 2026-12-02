#include <arm_neon.h>
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include "qcp_neon_ptr_ops.h"
#define qcp_assert(x) assert(x)
void test_neon(
    size_t batch,
    const float* input,
    uint16_t* output,
    const void* params)
{
  qcp_assert(batch != 0);
  qcp_assert(batch % sizeof(float) == 0);
  qcp_assert(input != 0);
  qcp_assert(output != 0);
  uint32x4_t vexp_bias;
  qcpo_vdupq_n_u32(&vexp_bias, 0x07800000U);
  float32x4_t vscale_to_inf;
  qcpo_vdupq_n_f32(&vscale_to_inf, 5192296858534827628530496329220096.0f);
  uint32x4_t vexpw_max;
  qcpo_vdupq_n_u32(&vexpw_max, 0x7F800000U);
  float32x4_t vscale_to_zero;
  qcpo_vdupq_n_f32(&vscale_to_zero, 7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34f);
  uint32x4_t vbias_min;
  qcpo_vdupq_n_u32(&vbias_min, 0x40000000U);
  uint16x8_t vexph_mask;
  qcpo_vdupq_n_u16(&vexph_mask, 0x7C00);
  uint16x8_t vmanth_mask;
  qcpo_vdupq_n_u16(&vmanth_mask, 0x0FFF);
  uint16x8_t vsignh_mask;
  qcpo_vdupq_n_u16(&vsignh_mask, 0x8000);
  uint16x8_t vnanh;
  qcpo_vdupq_n_u16(&vnanh, 0x7E00);
  uint16_t* o = output;
  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {
    float32x4_t vx0;
    qcpo_vld1q_f32(&vx0, input); input += 4;
    float32x4_t vx1;
    qcpo_vld1q_f32(&vx1, input); input += 4;
    float32x4_t vabsx0;
    qcpo_vabsq_f32(&vabsx0, &vx0);
    float32x4_t vabsx1;
    qcpo_vabsq_f32(&vabsx1, &vx1);
    uint32x4_t qcpv_h1;
    qcpo_vreinterpretq_u32_f32(&qcpv_h1, &vabsx0);
    uint32x4_t vbias0;
    qcpo_vaddq_u32(&vbias0, &qcpv_h1, &vexp_bias);
    uint32x4_t qcpv_h2;
    qcpo_vreinterpretq_u32_f32(&qcpv_h2, &vabsx1);
    uint32x4_t vbias1;
    qcpo_vaddq_u32(&vbias1, &qcpv_h2, &vexp_bias);
    float32x4_t vf0;
    qcpo_vmulq_f32(&vf0, &vabsx0, &vscale_to_inf);
    float32x4_t vf1;
    qcpo_vmulq_f32(&vf1, &vabsx1, &vscale_to_inf);
    uint32x4_t qcpv_h3;
    qcpo_vreinterpretq_u32_f32(&qcpv_h3, &vabsx0);
    uint32x4_t vnanmaskw0;
    qcpo_vcgtq_u32(&vnanmaskw0, &qcpv_h3, &vexpw_max);
    uint32x4_t qcpv_h4;
    qcpo_vreinterpretq_u32_f32(&qcpv_h4, &vabsx1);
    uint32x4_t vnanmaskw1;
    qcpo_vcgtq_u32(&vnanmaskw1, &qcpv_h4, &vexpw_max);
    {
      uint32x4_t qcpv_t1;
      qcpo_vandq_u32(&qcpv_t1, &vbias0, &vexpw_max);
      qcp_copy_uint32x4_t(&vbias0, &qcpv_t1);
    }
    {
      uint32x4_t qcpv_t2;
      qcpo_vandq_u32(&qcpv_t2, &vbias1, &vexpw_max);
      qcp_copy_uint32x4_t(&vbias1, &qcpv_t2);
    }
    {
      float32x4_t qcpv_t3;
      qcpo_vmulq_f32(&qcpv_t3, &vf0, &vscale_to_zero);
      qcp_copy_float32x4_t(&vf0, &qcpv_t3);
    }
    {
      float32x4_t qcpv_t4;
      qcpo_vmulq_f32(&qcpv_t4, &vf1, &vscale_to_zero);
      qcp_copy_float32x4_t(&vf1, &qcpv_t4);
    }
    uint16x4_t qcpv_h5;
    qcpo_vmovn_u32(&qcpv_h5, &vnanmaskw0);
    uint16x4_t qcpv_h6;
    qcpo_vmovn_u32(&qcpv_h6, &vnanmaskw1);
    uint16x8_t vnanmaskh0;
    qcpo_vcombine_u16(&vnanmaskh0, &qcpv_h5, &qcpv_h6);
    {
      uint32x4_t qcpv_t5;
      qcpo_vmaxq_u32(&qcpv_t5, &vbias0, &vbias_min);
      qcp_copy_uint32x4_t(&vbias0, &qcpv_t5);
    }
    {
      uint32x4_t qcpv_t6;
      qcpo_vmaxq_u32(&qcpv_t6, &vbias1, &vbias_min);
      qcp_copy_uint32x4_t(&vbias1, &qcpv_t6);
    }
    float32x4_t qcpv_h7;
    qcpo_vreinterpretq_f32_u32(&qcpv_h7, &vbias0);
    {
      float32x4_t qcpv_t7;
      qcpo_vaddq_f32(&qcpv_t7, &vf0, &qcpv_h7);
      qcp_copy_float32x4_t(&vf0, &qcpv_t7);
    }
    float32x4_t qcpv_h8;
    qcpo_vreinterpretq_f32_u32(&qcpv_h8, &vbias1);
    {
      float32x4_t qcpv_t8;
      qcpo_vaddq_f32(&qcpv_t8, &vf1, &qcpv_h8);
      qcp_copy_float32x4_t(&vf1, &qcpv_t8);
    }
    uint32x4_t qcpv_h9;
    qcpo_vreinterpretq_u32_f32(&qcpv_h9, &vf0);
    uint16x4_t qcpv_h10;
    qcpo_vshrn_n_u32(&qcpv_h10, &qcpv_h9, 13);
    uint32x4_t qcpv_h11;
    qcpo_vreinterpretq_u32_f32(&qcpv_h11, &vf1);
    uint16x4_t qcpv_h12;
    qcpo_vshrn_n_u32(&qcpv_h12, &qcpv_h11, 13);
    uint16x8_t vexph0;
    qcpo_vcombine_u16(&vexph0, &qcpv_h10, &qcpv_h12);
    uint32x4_t qcpv_h13;
    qcpo_vreinterpretq_u32_f32(&qcpv_h13, &vf0);
    uint16x4_t qcpv_h14;
    qcpo_vmovn_u32(&qcpv_h14, &qcpv_h13);
    uint32x4_t qcpv_h15;
    qcpo_vreinterpretq_u32_f32(&qcpv_h15, &vf1);
    uint16x4_t qcpv_h16;
    qcpo_vmovn_u32(&qcpv_h16, &qcpv_h15);
    uint16x8_t vmanth0;
    qcpo_vcombine_u16(&vmanth0, &qcpv_h14, &qcpv_h16);
    uint32x4_t qcpv_h17;
    qcpo_vreinterpretq_u32_f32(&qcpv_h17, &vx0);
    uint16x4_t qcpv_h18;
    qcpo_vshrn_n_u32(&qcpv_h18, &qcpv_h17, 16);
    uint32x4_t qcpv_h19;
    qcpo_vreinterpretq_u32_f32(&qcpv_h19, &vx1);
    uint16x4_t qcpv_h20;
    qcpo_vshrn_n_u32(&qcpv_h20, &qcpv_h19, 16);
    uint16x8_t vsignh0;
    qcpo_vcombine_u16(&vsignh0, &qcpv_h18, &qcpv_h20);
    {
      uint16x8_t qcpv_t9;
      qcpo_vandq_u16(&qcpv_t9, &vexph0, &vexph_mask);
      qcp_copy_uint16x8_t(&vexph0, &qcpv_t9);
    }
    {
      uint16x8_t qcpv_t10;
      qcpo_vandq_u16(&qcpv_t10, &vmanth0, &vmanth_mask);
      qcp_copy_uint16x8_t(&vmanth0, &qcpv_t10);
    }
    {
      uint16x8_t qcpv_t11;
      qcpo_vandq_u16(&qcpv_t11, &vsignh0, &vsignh_mask);
      qcp_copy_uint16x8_t(&vsignh0, &qcpv_t11);
    }
    uint16x8_t vh0;
    qcpo_vaddq_u16(&vh0, &vmanth0, &vexph0);
    {
      uint16x8_t qcpv_t12;
      qcpo_vbslq_u16(&qcpv_t12, &vnanmaskh0, &vnanh, &vh0);
      qcp_copy_uint16x8_t(&vh0, &qcpv_t12);
    }
    {
      uint16x8_t qcpv_t13;
      qcpo_vorrq_u16(&qcpv_t13, &vh0, &vsignh0);
      qcp_copy_uint16x8_t(&vh0, &qcpv_t13);
    }
    qcpo_vst1q_u16(o, &vh0); o += 8;
  }
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    float32x4_t vx;
    qcpo_vld1q_f32(&vx, input); input += 4;
    float32x4_t vabsx;
    qcpo_vabsq_f32(&vabsx, &vx);
    uint32x4_t qcpv_h21;
    qcpo_vreinterpretq_u32_f32(&qcpv_h21, &vabsx);
    uint32x4_t vbias;
    qcpo_vaddq_u32(&vbias, &qcpv_h21, &vexp_bias);
    float32x4_t vf;
    qcpo_vmulq_f32(&vf, &vabsx, &vscale_to_inf);
    uint32x4_t qcpv_h22;
    qcpo_vreinterpretq_u32_f32(&qcpv_h22, &vabsx);
    uint32x4_t vnanmaskw;
    qcpo_vcgtq_u32(&vnanmaskw, &qcpv_h22, &vexpw_max);
    {
      uint32x4_t qcpv_t14;
      qcpo_vandq_u32(&qcpv_t14, &vbias, &vexpw_max);
      qcp_copy_uint32x4_t(&vbias, &qcpv_t14);
    }
    {
      float32x4_t qcpv_t15;
      qcpo_vmulq_f32(&qcpv_t15, &vf, &vscale_to_zero);
      qcp_copy_float32x4_t(&vf, &qcpv_t15);
    }
    uint16x4_t vnanmaskh;
    qcpo_vmovn_u32(&vnanmaskh, &vnanmaskw);
    {
      uint32x4_t qcpv_t16;
      qcpo_vmaxq_u32(&qcpv_t16, &vbias, &vbias_min);
      qcp_copy_uint32x4_t(&vbias, &qcpv_t16);
    }
    float32x4_t qcpv_h23;
    qcpo_vreinterpretq_f32_u32(&qcpv_h23, &vbias);
    {
      float32x4_t qcpv_t17;
      qcpo_vaddq_f32(&qcpv_t17, &vf, &qcpv_h23);
      qcp_copy_float32x4_t(&vf, &qcpv_t17);
    }
    uint32x4_t qcpv_h24;
    qcpo_vreinterpretq_u32_f32(&qcpv_h24, &vf);
    uint16x4_t vexph;
    qcpo_vshrn_n_u32(&vexph, &qcpv_h24, 13);
    uint32x4_t qcpv_h25;
    qcpo_vreinterpretq_u32_f32(&qcpv_h25, &vf);
    uint16x4_t vmanth;
    qcpo_vmovn_u32(&vmanth, &qcpv_h25);
    uint32x4_t qcpv_h26;
    qcpo_vreinterpretq_u32_f32(&qcpv_h26, &vx);
    uint16x4_t vsignh;
    qcpo_vshrn_n_u32(&vsignh, &qcpv_h26, 16);
    uint16x4_t qcpv_h27;
    qcpo_vget_low_u16(&qcpv_h27, &vexph_mask);
    {
      uint16x4_t qcpv_t18;
      qcpo_vand_u16(&qcpv_t18, &vexph, &qcpv_h27);
      qcp_copy_uint16x4_t(&vexph, &qcpv_t18);
    }
    uint16x4_t qcpv_h28;
    qcpo_vget_low_u16(&qcpv_h28, &vmanth_mask);
    {
      uint16x4_t qcpv_t19;
      qcpo_vand_u16(&qcpv_t19, &vmanth, &qcpv_h28);
      qcp_copy_uint16x4_t(&vmanth, &qcpv_t19);
    }
    uint16x4_t qcpv_h29;
    qcpo_vget_low_u16(&qcpv_h29, &vsignh_mask);
    {
      uint16x4_t qcpv_t20;
      qcpo_vand_u16(&qcpv_t20, &vsignh, &qcpv_h29);
      qcp_copy_uint16x4_t(&vsignh, &qcpv_t20);
    }
    uint16x4_t vh;
    qcpo_vadd_u16(&vh, &vmanth, &vexph);
    uint16x4_t qcpv_h30;
    qcpo_vget_low_u16(&qcpv_h30, &vnanh);
    {
      uint16x4_t qcpv_t21;
      qcpo_vbsl_u16(&qcpv_t21, &vnanmaskh, &qcpv_h30, &vh);
      qcp_copy_uint16x4_t(&vh, &qcpv_t21);
    }
    {
      uint16x4_t qcpv_t22;
      qcpo_vorr_u16(&qcpv_t22, &vh, &vsignh);
      qcp_copy_uint16x4_t(&vh, &qcpv_t22);
    }
    qcpo_vst1_u16(o, &vh); o += 4;
  }
  if (batch != 0) {
    qcp_assert(batch % sizeof(float) == 0);
    qcp_assert(batch >= 1 * sizeof(float));
    qcp_assert(batch <= 3 * sizeof(float));
    float32x4_t vx;
    qcpo_vld1q_f32(&vx, input);
    float32x4_t vabsx;
    qcpo_vabsq_f32(&vabsx, &vx);
    uint32x4_t qcpv_h31;
    qcpo_vreinterpretq_u32_f32(&qcpv_h31, &vabsx);
    uint32x4_t vbias;
    qcpo_vaddq_u32(&vbias, &qcpv_h31, &vexp_bias);
    float32x4_t vf;
    qcpo_vmulq_f32(&vf, &vabsx, &vscale_to_inf);
    uint32x4_t qcpv_h32;
    qcpo_vreinterpretq_u32_f32(&qcpv_h32, &vabsx);
    uint32x4_t vnanmaskw;
    qcpo_vcgtq_u32(&vnanmaskw, &qcpv_h32, &vexpw_max);
    {
      uint32x4_t qcpv_t23;
      qcpo_vandq_u32(&qcpv_t23, &vbias, &vexpw_max);
      qcp_copy_uint32x4_t(&vbias, &qcpv_t23);
    }
    {
      float32x4_t qcpv_t24;
      qcpo_vmulq_f32(&qcpv_t24, &vf, &vscale_to_zero);
      qcp_copy_float32x4_t(&vf, &qcpv_t24);
    }
    uint16x4_t vnanmaskh;
    qcpo_vmovn_u32(&vnanmaskh, &vnanmaskw);
    {
      uint32x4_t qcpv_t25;
      qcpo_vmaxq_u32(&qcpv_t25, &vbias, &vbias_min);
      qcp_copy_uint32x4_t(&vbias, &qcpv_t25);
    }
    float32x4_t qcpv_h33;
    qcpo_vreinterpretq_f32_u32(&qcpv_h33, &vbias);
    {
      float32x4_t qcpv_t26;
      qcpo_vaddq_f32(&qcpv_t26, &vf, &qcpv_h33);
      qcp_copy_float32x4_t(&vf, &qcpv_t26);
    }
    uint32x4_t qcpv_h34;
    qcpo_vreinterpretq_u32_f32(&qcpv_h34, &vf);
    uint16x4_t vexph;
    qcpo_vshrn_n_u32(&vexph, &qcpv_h34, 13);
    uint32x4_t qcpv_h35;
    qcpo_vreinterpretq_u32_f32(&qcpv_h35, &vf);
    uint16x4_t vmanth;
    qcpo_vmovn_u32(&vmanth, &qcpv_h35);
    uint32x4_t qcpv_h36;
    qcpo_vreinterpretq_u32_f32(&qcpv_h36, &vx);
    uint16x4_t vsignh;
    qcpo_vshrn_n_u32(&vsignh, &qcpv_h36, 16);
    uint16x4_t qcpv_h37;
    qcpo_vget_low_u16(&qcpv_h37, &vexph_mask);
    {
      uint16x4_t qcpv_t27;
      qcpo_vand_u16(&qcpv_t27, &vexph, &qcpv_h37);
      qcp_copy_uint16x4_t(&vexph, &qcpv_t27);
    }
    uint16x4_t qcpv_h38;
    qcpo_vget_low_u16(&qcpv_h38, &vmanth_mask);
    {
      uint16x4_t qcpv_t28;
      qcpo_vand_u16(&qcpv_t28, &vmanth, &qcpv_h38);
      qcp_copy_uint16x4_t(&vmanth, &qcpv_t28);
    }
    uint16x4_t qcpv_h39;
    qcpo_vget_low_u16(&qcpv_h39, &vsignh_mask);
    {
      uint16x4_t qcpv_t29;
      qcpo_vand_u16(&qcpv_t29, &vsignh, &qcpv_h39);
      qcp_copy_uint16x4_t(&vsignh, &qcpv_t29);
    }
    uint16x4_t vh;
    qcpo_vadd_u16(&vh, &vmanth, &vexph);
    uint16x4_t qcpv_h40;
    qcpo_vget_low_u16(&qcpv_h40, &vnanh);
    {
      uint16x4_t qcpv_t30;
      qcpo_vbsl_u16(&qcpv_t30, &vnanmaskh, &qcpv_h40, &vh);
      qcp_copy_uint16x4_t(&vh, &qcpv_t30);
    }
    {
      uint16x4_t qcpv_t31;
      qcpo_vorr_u16(&qcpv_t31, &vh, &vsignh);
      qcp_copy_uint16x4_t(&vh, &qcpv_t31);
    }
    if (batch & (2 * sizeof(float))) {
      uint32x2_t qcpv_h41;
      qcpo_vreinterpret_u32_u16(&qcpv_h41, &vh);
      qcpo_vst1_lane_u32((void*) o, &qcpv_h41, 0); o += 2;
      uint16x4_t qcpv_dup1;
      qcp_copy_uint16x4_t(&qcpv_dup1, &vh);
      {
        uint16x4_t qcpv_t32;
        qcpo_vext_u16(&qcpv_t32, &vh, &qcpv_dup1, 2);
        qcp_copy_uint16x4_t(&vh, &qcpv_t32);
      }
    }
    if (batch & (1 * sizeof(float))) {
      qcpo_vst1_lane_u16(o, &vh, 0);
    }
  }
}
