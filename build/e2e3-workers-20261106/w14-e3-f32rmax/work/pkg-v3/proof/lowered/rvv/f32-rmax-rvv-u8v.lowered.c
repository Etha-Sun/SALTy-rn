#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-rminmax/rvv.c.in
//   Generator: tools/xngen
//
// Copyright 2023 SiFive, Inc.
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <math.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/intrinsics-polyfill.h"
#include "src/xnnpack/vunary.h"


void xnn_f32_rmax_ukernel__rvv_u8v(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t N = batch >> 2;
  size_t avl;
  size_t vl = __riscv_vsetvl_e32m8(N);

  vfloat32m8_t t0;
  qcp_p_vle32_v_f32m8(&t0, input, vl);
  input += vl;

  for (avl = N - vl; avl != 0; ) {
    {
    vl = __riscv_vsetvl_e32m8(avl);
    vfloat32m8_t vec;
    qcp_p_vle32_v_f32m8(&vec, input, vl);
    vfloat32m8_t qcpv_t1;
    qcp_p_vfmax_vv_f32m8_tu(&qcpv_t1, &t0, &t0, &vec, vl);
    qcp_p_copy_vfloat32m8_t(&t0, &qcpv_t1);
  }
    avl -= vl;
    input += vl;
  }

  vfloat32m1_t fmax;
  qcp_p_vle32_v_f32m1(&fmax, output + 0, 1);
  vfloat32m1_t qcpv_t2;
  qcp_p_vfredmax_vs_f32m8_f32m1(&qcpv_t2, &t0, &fmax, N);
  output[0] = qcp_p_vfmv_f_s_f32m1_f32(&qcpv_t2);
}
