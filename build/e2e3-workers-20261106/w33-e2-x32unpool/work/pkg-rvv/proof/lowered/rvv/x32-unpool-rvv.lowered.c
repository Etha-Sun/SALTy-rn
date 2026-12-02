#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/unpool.h"


void xnn_x32_unpool_ukernel__rvv(
    size_t kernel_elements,
    size_t channels,
    uint32_t fill,
    const uint32_t* input,
    const uint32_t* index,
    uint32_t** output)
{
  // Pre-initialize outputs with constant.
  const size_t vlmax = __riscv_vsetvlmax_e32m8();
  vuint32m8_t vfill;
  qcp_p_vmv_v_x_u32m8(&vfill, fill, vlmax);
  uint32_t** os = output;
  do {
    uint32_t* o = *os; os += 1;
    size_t c = channels;
    do {
      const size_t n = __riscv_vsetvl_e32m8(c);
      qcp_p_vse32_v_u32m8(o, &vfill, n);
      o += n;
      c -= n;
    } while (c != 0);
    kernel_elements -= 1;  /* R15: moved from the do-while condition */
  } while (kernel_elements != 0);

  // Copy indexed elements to output.
  size_t offset = 0;
  do {
    const uint32_t i = *index; index += 1;
    *((uint32_t*) ((uintptr_t) output[i] + offset)) = *input; input += 1;
    offset += sizeof(uint32_t);
    channels -= 1;  /* R15: moved from the do-while condition */
  } while (channels != 0);
}
