// Copyright 2019 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/ibilinear.h"


void xnn_f32_ibilinear_ukernel__rvv_u4v(
    size_t output_pixels,
    size_t channels,
    const float** restrict input,
    size_t input_offset,
    const float* restrict weights,
    float* restrict output,
    size_t output_increment)
{
  assert(output_pixels != 0);
  assert(channels != 0);
  assert(channels % sizeof(float) == 0);

  do {
    const float* i0 = (const float*) ((uintptr_t) input[0] + input_offset);
    const float* i1 = (const float*) ((uintptr_t) input[1] + input_offset);
    const float* i2 = (const float*) ((uintptr_t) input[2] + input_offset);
    const float* i3 = (const float*) ((uintptr_t) input[3] + input_offset);
    input += 4;

    const float valphah = weights[0];
    const float valphav = weights[1];
    weights += 2;

    size_t c = channels >> 2;
    do {
      const size_t vl = __riscv_vsetvl_e32m4(c);
      c -= vl;

      const vfloat32m4_t vtl = __riscv_vle32_v_f32m4(i0, vl);
      const vfloat32m4_t vtr = __riscv_vle32_v_f32m4(i1, vl);
      const vfloat32m4_t vbl = __riscv_vle32_v_f32m4(i2, vl);
      const vfloat32m4_t vbr = __riscv_vle32_v_f32m4(i3, vl);
      i0 += vl;
      i1 += vl;
      i2 += vl;
      i3 += vl;

      const vfloat32m4_t vtd = __riscv_vfsub_vv_f32m4(vtr, vtl, vl);
      const vfloat32m4_t vbd = __riscv_vfsub_vv_f32m4(vbr, vbl, vl);

      const vfloat32m4_t vtdh = __riscv_vfmul_vf_f32m4(vtd, valphah, vl);
      const vfloat32m4_t vbdh = __riscv_vfmul_vf_f32m4(vbd, valphah, vl);

      const vfloat32m4_t vt = __riscv_vfadd_vv_f32m4(vtl, vtdh, vl);
      const vfloat32m4_t vb = __riscv_vfadd_vv_f32m4(vbl, vbdh, vl);

      const vfloat32m4_t vd = __riscv_vfsub_vv_f32m4(vb, vt, vl);

      const vfloat32m4_t vdv = __riscv_vfmul_vf_f32m4(vd, valphav, vl);

      const vfloat32m4_t vo = __riscv_vfadd_vv_f32m4(vt, vdv, vl);

      __riscv_vse32_v_f32m4(output, vo, vl);
      output += vl;
    } while (c != 0);

    output = (float*) ((uintptr_t) output + output_increment);
    output_pixels -= 1;  /* R15: moved from the do-while condition */
  } while (output_pixels != 0);
}
