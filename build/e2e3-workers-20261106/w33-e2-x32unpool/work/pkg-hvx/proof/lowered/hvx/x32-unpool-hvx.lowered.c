#include "qcp_hvx_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <hexagon_protos.h>
#include <hexagon_types.h>
#include <hvx_hexagon_protos.h>

#include "src/xnnpack/intrinsics-polyfill.h"
#include "src/xnnpack/unpool.h"


void xnn_x32_unpool_ukernel__hvx(
    size_t kernel_elements,
    size_t channels,
    uint32_t fill,
    const uint32_t* input,
    const uint32_t* index,
    uint32_t** output)
{
  // Pre-initialize outputs with constant.
  HVX_Vector vfill;
  qcp_p_Q6_V_vsplat_R(&vfill, (int) fill);
  uint32_t** os = output;
  while (1) {
    uint32_t* o = *os; os += 1;
    size_t c = channels;
    for (; c >= 32; c -= 32) {
      qcp_p_store_HVX_UVector_uint32_t(o, &vfill);
      o += 32;
    }
    if (c != 0) {
      qcp_p_Q6_V_vstu_variable(o, c * sizeof(uint32_t), &vfill);
    }
    kernel_elements -= 1;  /* R15: moved from the do-while condition */
    if (!(kernel_elements != 0)) break;  /* R58: moved from the do-while condition */
  }

  // Copy indexed elements to output.
  size_t offset = 0;
  while (1) {
    const uint32_t i = *index; index += 1;
    *((uint32_t*) ((uintptr_t) output[i] + offset)) = *input; input += 1;
    offset += sizeof(uint32_t);
    channels -= 1;  /* R15: moved from the do-while condition */
    if (!(channels != 0)) break;  /* R58: moved from the do-while condition */
  }
}
