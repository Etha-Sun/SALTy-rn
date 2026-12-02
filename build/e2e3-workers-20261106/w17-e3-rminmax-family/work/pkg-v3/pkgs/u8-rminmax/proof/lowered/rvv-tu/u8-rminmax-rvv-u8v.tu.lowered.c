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


void xnn_u8_rminmax_ukernel__rvv_u8v(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const void* params)
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t vlmax = __riscv_vsetvl_e8m8(batch); batch -= vlmax;
  vuint8m8_t vmin;
  qcp_p_vle8_v_u8m8(&vmin, input, vlmax); input += vlmax;
  vuint8m8_t vmax;
  qcp_p_copy_vuint8m8_t(&vmax, &vmin);

  while (batch > 0) {
    size_t vl = __riscv_vsetvl_e8m8(batch); batch -= vl;
    vuint8m8_t vinput;
    qcp_p_vle8_v_u8m8(&vinput, input, vl); input += vl;
    vuint8m8_t qcpv_t1;
    qcp_p_vminu_vv_u8m8_tu(&qcpv_t1, &vmin, &vmin, &vinput, vl);
    qcp_p_copy_vuint8m8_t(&vmin, &qcpv_t1);
    vuint8m8_t qcpv_t2;
    qcp_p_vmaxu_vv_u8m8_tu(&qcpv_t2, &vmax, &vmax, &vinput, vl);
    qcp_p_copy_vuint8m8_t(&vmax, &qcpv_t2);
  }

  vuint8m1_t min;
  qcp_p_vle8_v_u8m1(&min, output, 1);
  vuint8m1_t max;
  qcp_p_vle8_v_u8m1(&max, output + 1, 1);
  vuint8m1_t qcpv_t3;
  qcp_p_vredminu(&qcpv_t3, &vmin, &min, vlmax);
  output[0] = qcp_p_vmv_x_s_u8m1_u8(&qcpv_t3);
  vuint8m1_t qcpv_t4;
  qcp_p_vredmaxu(&qcpv_t4, &vmax, &max, vlmax);
  output[1] = qcp_p_vmv_x_s_u8m1_u8(&qcpv_t4);
}
