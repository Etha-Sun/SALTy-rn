#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/s8-rminmax/rvv.c.in
//   Generator: tools/xngen
//
// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/reduce.h"


void xnn_s8_rmax_ukernel__rvv_u8v(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const void* params)
{
  assert(batch != 0);
  assert(batch % sizeof(int8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t vlmax = __riscv_vsetvl_e8m8(batch); batch -= vlmax;
  vint8m8_t vmax;
  qcp_p_vle8_v_i8m8(&vmax, input, vlmax); input += vlmax;

  while (batch > 0) {
    size_t vl = __riscv_vsetvl_e8m8(batch); batch -= vl;
    vint8m8_t vinput;
    qcp_p_vle8_v_i8m8(&vinput, input, vl); input += vl;
    vint8m8_t qcpv_t1;
    qcp_p_vmax_vv_i8m8_tu(&qcpv_t1, &vmax, &vmax, &vinput, vl);
    qcp_p_copy_vint8m8_t(&vmax, &qcpv_t1);
  }

  vint8m1_t max;
  qcp_p_vle8_v_i8m1(&max, output + 0, 1);
  vint8m1_t qcpv_t2;
  qcp_p_vredmax(&qcpv_t2, &vmax, &max, vlmax);
  output[0] = qcp_p_vmv_x_s_i8m1_i8(&qcpv_t2);
}
