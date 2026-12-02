#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/lut.h"


void xnn_x8_lut_ukernel__rvv_u8v(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const uint8_t* restrict table)
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  do {
    const size_t n = __riscv_vsetvl_e8m8(batch);
    vuint8m8_t vx;
    qcp_p_vle8_v_u8m8(&vx, input, n);
    input += n;
    vuint8m8_t vy;
    qcp_p_vluxei8_v_u8m8(&vy, table, &vx, n);
    qcp_p_vse8_v_u8m8(output, &vy, n);
    output += n;
    batch -= n;
  } while (batch != 0);
}
