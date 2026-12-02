// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vmulcaddc.h"


void xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x(
    size_t rows,
    size_t channels,
    const float* restrict input,
    size_t input_stride,
    const float* restrict weights,
    float* restrict output,
    size_t output_stride,
    const struct xnn_f32_minmax_params* restrict params) XNN_OOB_READS
{
  assert(rows != 0);
  assert(channels != 0);
  assert(channels % sizeof(float) == 0);

  const float* i0 = input;
  float* o0 = output;
  const float* i1 = (const float*) ((uintptr_t) i0 + input_stride);
  float* o1 = (float*) ((uintptr_t) o0 + output_stride);

  const size_t input_increment = input_stride * 2 - channels;
  const size_t output_increment = output_stride * 2 - channels;

  const float vmin = params->scalar.min;
  const float vmax = params->scalar.max;
  do {
    if XNN_UNPREDICTABLE(rows < 2) {
      i1 = i0;
      o1 = o0;
    }

    const float* w = weights;
    size_t c = channels;
    for (; c >= 4 * sizeof(float); c -= 4 * sizeof(float)) {
      const size_t vl = __riscv_vsetvl_e32m1(4);

      const vfloat32m1_t vscale0123 = __riscv_vle32_v_f32m1(w, vl);

      vfloat32m1_t vacc0x0123 = __riscv_vle32_v_f32m1(i0, vl);
      i0 += 4;
      vfloat32m1_t vacc1x0123 = __riscv_vle32_v_f32m1(i1, vl);
      i1 += 4;

      vacc0x0123 = __riscv_vfmul_vv_f32m1(vacc0x0123, vscale0123, vl);
      vacc1x0123 = __riscv_vfmul_vv_f32m1(vacc1x0123, vscale0123, vl);

      const vfloat32m1_t vbias0123 = __riscv_vle32_v_f32m1(w + 4, vl);

      vacc0x0123 = __riscv_vfadd_vv_f32m1(vacc0x0123, vbias0123, vl);
      vacc1x0123 = __riscv_vfadd_vv_f32m1(vacc1x0123, vbias0123, vl);

      vacc0x0123 = __riscv_vfmax_vf_f32m1(vacc0x0123, vmin, vl);
      vacc1x0123 = __riscv_vfmax_vf_f32m1(vacc1x0123, vmin, vl);

      vacc0x0123 = __riscv_vfmin_vf_f32m1(vacc0x0123, vmax, vl);
      vacc1x0123 = __riscv_vfmin_vf_f32m1(vacc1x0123, vmax, vl);

      __riscv_vse32_v_f32m1(o0, vacc0x0123, vl);
      o0 += 4;
      __riscv_vse32_v_f32m1(o1, vacc1x0123, vl);
      o1 += 4;

      w += 8;
    }
    if XNN_UNLIKELY(c != 0) {
      const size_t vl = __riscv_vsetvl_e32m1(c >> 2);

      const vfloat32m1_t vscale0123 = __riscv_vle32_v_f32m1(w, vl);

      vfloat32m1_t vacc0x0123 = __riscv_vle32_v_f32m1(i0, vl);
      i0 = (const float*) ((uintptr_t) i0 + c);
      vfloat32m1_t vacc1x0123 = __riscv_vle32_v_f32m1(i1, vl);
      i1 = (const float*) ((uintptr_t) i1 + c);

      vacc0x0123 = __riscv_vfmul_vv_f32m1(vacc0x0123, vscale0123, vl);
      vacc1x0123 = __riscv_vfmul_vv_f32m1(vacc1x0123, vscale0123, vl);

      const vfloat32m1_t vbias0123 = __riscv_vle32_v_f32m1(w + 4, vl);

      vacc0x0123 = __riscv_vfadd_vv_f32m1(vacc0x0123, vbias0123, vl);
      vacc1x0123 = __riscv_vfadd_vv_f32m1(vacc1x0123, vbias0123, vl);

      vacc0x0123 = __riscv_vfmax_vf_f32m1(vacc0x0123, vmin, vl);
      vacc1x0123 = __riscv_vfmax_vf_f32m1(vacc1x0123, vmin, vl);

      vacc0x0123 = __riscv_vfmin_vf_f32m1(vacc0x0123, vmax, vl);
      vacc1x0123 = __riscv_vfmin_vf_f32m1(vacc1x0123, vmax, vl);

      __riscv_vse32_v_f32m1(o0, vacc0x0123, vl);
      o0 = (float*) ((uintptr_t) o0 + c);
      __riscv_vse32_v_f32m1(o1, vacc1x0123, vl);
      o1 = (float*) ((uintptr_t) o1 + c);
    }
    i0 = (const float*) ((uintptr_t) i0 + input_increment);
    o0 = (float*) ((uintptr_t) o0 + output_increment);
    i1 = (const float*) ((uintptr_t) i1 + input_increment);
    o1 = (float*) ((uintptr_t) o1 + output_increment);
    rows = doz(rows, 2);
  } while (rows != 0);
}
