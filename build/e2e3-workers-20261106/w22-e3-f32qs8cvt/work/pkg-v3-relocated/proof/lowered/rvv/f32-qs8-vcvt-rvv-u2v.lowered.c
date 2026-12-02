#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-qs8-vcvt/rvv.c.in
//   Generator: tools/xngen
//
// Copyright 2024 Imagination Technologies, inc.
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>

#include <riscv_vector.h>

#include "src/xnnpack/math.h"
#include "src/xnnpack/vcvt.h"


void xnn_f32_qs8_vcvt_ukernel__rvv_u2v(
    size_t batch,
    const float* input,
    int8_t* output,
    const struct xnn_f32_qs8_cvt_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  batch >>= XNN_LOG2_SIZEOF_FLOAT;

  const float scale = params->scalar.scale;
  // TODO: Clamp may not be necessary. RISCV spec doesn't say if vncvt saturates...
  const float output_min_less_zero_point = (float) ((int32_t) -128 - (int32_t) params->scalar.output_zero_point);
  const float output_max_less_zero_point = (float) ((int32_t) 127 - (int32_t) params->scalar.output_zero_point);
  const int32_t output_zero_point = params->scalar.output_zero_point;

  for (; batch > 0; ) {
    const int32_t n = __riscv_vsetvl_e32m2(batch); batch -= n;

    vfloat32m2_t x_f32v;
    qcp_p_vle32_v_f32m2(&x_f32v, input, n); input += n;

    vfloat32m2_t qcpv_t1;
    qcp_p_vfmul_vf_f32m2(&qcpv_t1, &x_f32v, scale, n);
    qcp_p_copy_vfloat32m2_t(&x_f32v, &qcpv_t1);
    vfloat32m2_t qcpv_t2;
    qcp_p_vfmax_vf_f32m2(&qcpv_t2, &x_f32v, output_min_less_zero_point, n);
    qcp_p_copy_vfloat32m2_t(&x_f32v, &qcpv_t2);
    vfloat32m2_t qcpv_t3;
    qcp_p_vfmin_vf_f32m2(&qcpv_t3, &x_f32v, output_max_less_zero_point, n);
    qcp_p_copy_vfloat32m2_t(&x_f32v, &qcpv_t3);

    vint32m2_t y_i32v;
    qcp_p_vfcvt_x_f_v_i32m2(&y_i32v, &x_f32v, n);
    vint32m2_t qcpv_t4;
    qcp_p_vadd_vx_i32m2(&qcpv_t4, &y_i32v, output_zero_point, n);
    qcp_p_copy_vint32m2_t(&y_i32v, &qcpv_t4);

    vint8mf2_t qcpv_t5;
    vint16m1_t qcpv_t6;
    qcp_p_vncvt_x_x_w_i16m1(&qcpv_t6, &y_i32v, n);
    qcp_p_vncvt_x_x_w_i8mf2(&qcpv_t5, &qcpv_t6, n);
    qcp_p_vse8_v_i8mf2(output, &qcpv_t5, n); output += n;
  }
}
