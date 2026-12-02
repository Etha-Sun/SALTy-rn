#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2026 The Vekto project
//
// RISC-V Vector (RVV) port of src/qs8-vprelu/gen/qs8-vprelu-avx2-u16.c.
// Same arithmetic as the AVX2 kernel (int32 PReLU, fp32 rescale, clamp,
// magic-bias rounding, saturating narrow); vector-length agnostic.

#include <assert.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/vbinary.h"


void xnn_qs8_vprelu_ukernel__rvv_u1v(
    size_t batch,
    const int8_t* input_a,
    const int8_t* input_b,
    int8_t* output,
    const union xnn_qs8_vprelu_scalar_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(int8_t) == 0);
  assert(input_a != NULL);
  assert(input_b != NULL);
  assert(output != NULL);

  const int32_t input_zero_point = params->scalar.input_zero_point;
  const int32_t slope_zero_point = params->scalar.slope_zero_point;
  const float positive_multiplier = params->scalar.positive_multiplier;
  const float negative_multiplier = params->scalar.negative_multiplier;
  const float output_min_less_zero_point = (int32_t) params->scalar.output_min - (int32_t) params->scalar.output_zero_point;
  const float output_max_less_zero_point = (int32_t) params->scalar.output_max - (int32_t) params->scalar.output_zero_point;
  const float magic_bias = 12582912.0f;
  const int32_t magic_bias_less_output_zero_point = INT32_C(0x4B400000) - (int32_t) params->scalar.output_zero_point;

  do {
    const size_t n = __riscv_vsetvl_e8m1(batch);

    vint8m1_t va_i8v;
    qcp_p_vle8_v_i8m1(&va_i8v, input_a, n); input_a += n;
    vint8m1_t vb_i8v;
    qcp_p_vle8_v_i8m1(&vb_i8v, input_b, n); input_b += n;
    vint32m4_t va_i32v;
    qcp_p_vsext_vf4_i32m4(&va_i32v, &va_i8v, n);
    vint32m4_t vb_i32v;
    qcp_p_vsext_vf4_i32m4(&vb_i32v, &vb_i8v, n);

    vint32m4_t va_sub;
    qcp_p_vsub_vx_i32m4(&va_sub, &va_i32v, input_zero_point, n);
    vint32m4_t vb_sub;
    qcp_p_vsub_vx_i32m4(&vb_sub, &vb_i32v, slope_zero_point, n);
    vbool8_t vcompare;
    qcp_p_vmslt_vx_i32m4_b8(&vcompare, &va_sub, 0, n);
    vint32m4_t vprod;
    qcp_p_vmul_vv_i32m4(&vprod, &va_sub, &vb_sub, n);
    vint32m4_t vacc;
    qcp_p_vmerge_vvm_i32m4(&vacc, &va_sub, &vprod, &vcompare, n);

    vfloat32m4_t vscale;
    qcp_p_vfmv_v_f_f32m4(&vscale, positive_multiplier, n);
    vfloat32m4_t qcpv_t1;
    qcp_p_vfmerge_vfm_f32m4(&qcpv_t1, &vscale, negative_multiplier, &vcompare, n);
    qcp_p_copy_vfloat32m4_t(&vscale, &qcpv_t1);
    vfloat32m4_t vfpacc;
    qcp_p_vfcvt_f_x_v_f32m4(&vfpacc, &vacc, n);
    vfloat32m4_t qcpv_t2;
    qcp_p_vfmul_vv_f32m4(&qcpv_t2, &vfpacc, &vscale, n);
    qcp_p_copy_vfloat32m4_t(&vfpacc, &qcpv_t2);

    vfloat32m4_t qcpv_t3;
    qcp_p_vfmax_vf_f32m4(&qcpv_t3, &vfpacc, output_min_less_zero_point, n);
    qcp_p_copy_vfloat32m4_t(&vfpacc, &qcpv_t3);
    vfloat32m4_t qcpv_t4;
    qcp_p_vfmin_vf_f32m4(&qcpv_t4, &vfpacc, output_max_less_zero_point, n);
    qcp_p_copy_vfloat32m4_t(&vfpacc, &qcpv_t4);
    vfloat32m4_t qcpv_t5;
    qcp_p_vfadd_vf_f32m4(&qcpv_t5, &vfpacc, magic_bias, n);
    qcp_p_copy_vfloat32m4_t(&vfpacc, &qcpv_t5);
    vint32m4_t vout_i32v;
    qcp_p_vreinterpret_v_f32m4_i32m4(&vout_i32v, &vfpacc);
    vint32m4_t qcpv_t6;
    qcp_p_vsub_vx_i32m4(&qcpv_t6, &vout_i32v, magic_bias_less_output_zero_point, n);
    qcp_p_copy_vint32m4_t(&vout_i32v, &qcpv_t6);

    vint16m2_t vout_i16v;
    qcp_p_vnclip_wx_i16m2(&vout_i16v, &vout_i32v, 0, __RISCV_VXRM_RNU, n);
    vint8m1_t vout_i8v;
    qcp_p_vnclip_wx_i8m1(&vout_i8v, &vout_i16v, 0, __RISCV_VXRM_RNU, n);
    qcp_p_vse8_v_i8m1(output, &vout_i8v, n); output += n;

    batch -= n;
  } while (batch != 0);
}
