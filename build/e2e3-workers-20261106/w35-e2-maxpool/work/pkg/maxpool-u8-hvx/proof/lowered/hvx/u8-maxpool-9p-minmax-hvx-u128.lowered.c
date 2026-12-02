#include "qcp_hvx_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-maxpool/maxpool.c.in
//   Generator: tools/xngen
//
// Copyright 2025 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>


// On some architectures, we have max(u8, u8) but not max(s8, s8). We can emulate max(s8, s8) on these architectures by
// xoring with the sign bit mask.
#define xnn_load_impl(x) xnn_loadu_u8(x)
#define xnn_load_tail_impl(x, c) xnn_load_tail_u8(x, c)
#define xnn_load_tail_safe_impl(x, c) xnn_load_tail_safe_u8(x, c)
#define xnn_pre_store_impl(x) x

#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/simd/u8-hvx.h"

void xnn_u8_maxpool_minmax_ukernel_9p__hvx_u128(
    size_t output_pixels,
    size_t kernel_elements,
    size_t channels,
    const uint8_t** input,
    size_t input_offset,
    size_t input_pixel_stride,
    uint8_t* output,
    size_t input_increment,
    size_t output_increment,
    const struct xnn_u8_minmax_params* restrict params)
{
  assert(output_pixels != 0);
  assert(channels != 0);

  xnn_simd_u8_t vmin;
  qcp_p_xnn_set1_u8(&vmin, params->scalar.min);
  xnn_simd_u8_t vmax;
  qcp_p_xnn_set1_u8(&vmax, params->scalar.max);
  XNN_FORCE_REALIZATION(vmin);
  XNN_FORCE_REALIZATION(vmax);

  do {
    const uint8_t** i = (const uint8_t**) input;

    // First pass: load the inputs, store the max pool in the output.
    const uint8_t* i0 = *i; i += 1;
    const uint8_t* i1;
    if (1 < kernel_elements) { i1 = *i; i += 1; } else { i1 = i0; }
    const uint8_t* i2;
    if (2 < kernel_elements) { i2 = *i; i += 1; } else { i2 = i0; }
    const uint8_t* i3;
    if (3 < kernel_elements) { i3 = *i; i += 1; } else { i3 = i0; }
    const uint8_t* i4;
    if (4 < kernel_elements) { i4 = *i; i += 1; } else { i4 = i0; }
    const uint8_t* i5;
    if (5 < kernel_elements) { i5 = *i; i += 1; } else { i5 = i0; }
    const uint8_t* i6;
    if (6 < kernel_elements) { i6 = *i; i += 1; } else { i6 = i0; }
    const uint8_t* i7;
    if (7 < kernel_elements) { i7 = *i; i += 1; } else { i7 = i0; }
    const uint8_t* i8;
    if (8 < kernel_elements) { i8 = *i; i += 1; } else { i8 = i0; }
    i0 = (const uint8_t*) ((uintptr_t) i0 + input_offset);
    i1 = (const uint8_t*) ((uintptr_t) i1 + input_offset);
    i2 = (const uint8_t*) ((uintptr_t) i2 + input_offset);
    i3 = (const uint8_t*) ((uintptr_t) i3 + input_offset);
    i4 = (const uint8_t*) ((uintptr_t) i4 + input_offset);
    i5 = (const uint8_t*) ((uintptr_t) i5 + input_offset);
    i6 = (const uint8_t*) ((uintptr_t) i6 + input_offset);
    i7 = (const uint8_t*) ((uintptr_t) i7 + input_offset);
    i8 = (const uint8_t*) ((uintptr_t) i8 + input_offset);

    uint8_t* o = (uint8_t*) output;
    size_t c = channels;
    for (; c >= 128; c -= 128) {
      xnn_simd_u8_t vi0;
      qcp_p_xnn_loadu_u8(&vi0, i0); i0 += 128;
      xnn_simd_u8_t vi1;
      qcp_p_xnn_loadu_u8(&vi1, i1); i1 += 128;
      xnn_simd_u8_t vi2;
      qcp_p_xnn_loadu_u8(&vi2, i2); i2 += 128;
      xnn_simd_u8_t vi3;
      qcp_p_xnn_loadu_u8(&vi3, i3); i3 += 128;
      xnn_simd_u8_t vi4;
      qcp_p_xnn_loadu_u8(&vi4, i4); i4 += 128;
      xnn_simd_u8_t vi5;
      qcp_p_xnn_loadu_u8(&vi5, i5); i5 += 128;
      xnn_simd_u8_t vi6;
      qcp_p_xnn_loadu_u8(&vi6, i6); i6 += 128;
      xnn_simd_u8_t vi7;
      qcp_p_xnn_loadu_u8(&vi7, i7); i7 += 128;
      xnn_simd_u8_t vi8;
      qcp_p_xnn_loadu_u8(&vi8, i8); i8 += 128;

      xnn_simd_u8_t vmax018;
      HVX_Vector qcpv_t1;
      qcp_p_xnn_max_u8(&qcpv_t1, &vi0, &vi1);
      qcp_p_xnn_max_u8(&vmax018, &qcpv_t1, &vi8);
      xnn_simd_u8_t vmax23;
      qcp_p_xnn_max_u8(&vmax23, &vi2, &vi3);
      xnn_simd_u8_t vmax45;
      qcp_p_xnn_max_u8(&vmax45, &vi4, &vi5);
      xnn_simd_u8_t vmax67;
      qcp_p_xnn_max_u8(&vmax67, &vi6, &vi7);

      xnn_simd_u8_t vmax2345;
      qcp_p_xnn_max_u8(&vmax2345, &vmax23, &vmax45);
      xnn_simd_u8_t vmax01678;
      qcp_p_xnn_max_u8(&vmax01678, &vmax018, &vmax67);
      xnn_simd_u8_t vacc;
      qcp_p_xnn_max_u8(&vacc, &vmax2345, &vmax01678);

      HVX_Vector qcpv_t2;
      qcp_p_xnn_max_u8(&qcpv_t2, &vacc, &vmin);
      qcp_p_copy_HVX_Vector(&vacc, &qcpv_t2);
      HVX_Vector qcpv_t3;
      qcp_p_xnn_min_u8(&qcpv_t3, &vacc, &vmax);
      qcp_p_copy_HVX_Vector(&vacc, &qcpv_t3);

      ; /* R55 removed: vacc = xnn_pre_store_impl(vacc); */

      qcp_p_xnn_storeu_u8(o, &vacc); o += 128;
    }
    if (c > 0) {
      xnn_simd_u8_t vi0;
      qcp_p_xnn_load_tail_u8(&vi0, i0, c);
      xnn_simd_u8_t vi1;
      qcp_p_xnn_load_tail_u8(&vi1, i1, c);
      xnn_simd_u8_t vi2;
      qcp_p_xnn_load_tail_u8(&vi2, i2, c);
      xnn_simd_u8_t vi3;
      qcp_p_xnn_load_tail_u8(&vi3, i3, c);
      xnn_simd_u8_t vi4;
      qcp_p_xnn_load_tail_u8(&vi4, i4, c);
      xnn_simd_u8_t vi5;
      qcp_p_xnn_load_tail_u8(&vi5, i5, c);
      xnn_simd_u8_t vi6;
      qcp_p_xnn_load_tail_u8(&vi6, i6, c);
      xnn_simd_u8_t vi7;
      qcp_p_xnn_load_tail_u8(&vi7, i7, c);
      xnn_simd_u8_t vi8;
      qcp_p_xnn_load_tail_u8(&vi8, i8, c);

      xnn_simd_u8_t vmax018;
      HVX_Vector qcpv_t4;
      qcp_p_xnn_max_u8(&qcpv_t4, &vi0, &vi1);
      qcp_p_xnn_max_u8(&vmax018, &qcpv_t4, &vi8);
      xnn_simd_u8_t vmax23;
      qcp_p_xnn_max_u8(&vmax23, &vi2, &vi3);
      xnn_simd_u8_t vmax45;
      qcp_p_xnn_max_u8(&vmax45, &vi4, &vi5);
      xnn_simd_u8_t vmax67;
      qcp_p_xnn_max_u8(&vmax67, &vi6, &vi7);

      xnn_simd_u8_t vmax2345;
      qcp_p_xnn_max_u8(&vmax2345, &vmax23, &vmax45);
      xnn_simd_u8_t vmax01678;
      qcp_p_xnn_max_u8(&vmax01678, &vmax018, &vmax67);
      xnn_simd_u8_t vacc;
      qcp_p_xnn_max_u8(&vacc, &vmax2345, &vmax01678);

      HVX_Vector qcpv_t5;
      qcp_p_xnn_max_u8(&qcpv_t5, &vacc, &vmin);
      qcp_p_copy_HVX_Vector(&vacc, &qcpv_t5);
      HVX_Vector qcpv_t6;
      qcp_p_xnn_min_u8(&qcpv_t6, &vacc, &vmax);
      qcp_p_copy_HVX_Vector(&vacc, &qcpv_t6);

      ; /* R55 removed: vacc = xnn_pre_store_impl(vacc); */

      qcp_p_xnn_store_tail_u8(o, &vacc, c); o += c;
    }

    // Passes 1 - n: Max more inputs to the output.
    o = (uint8_t*) output;
    for (ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9; k > 0; k -= 9) {
      const uint8_t* i0__s4 = *i; i += 1;
      const uint8_t* i1__s4;
      if (1 < k) { i1__s4 = *i; i += 1; } else { i1__s4 = i0__s4; }
      const uint8_t* i2__s4;
      if (2 < k) { i2__s4 = *i; i += 1; } else { i2__s4 = i0__s4; }
      const uint8_t* i3__s4;
      if (3 < k) { i3__s4 = *i; i += 1; } else { i3__s4 = i0__s4; }
      const uint8_t* i4__s4;
      if (4 < k) { i4__s4 = *i; i += 1; } else { i4__s4 = i0__s4; }
      const uint8_t* i5__s4;
      if (5 < k) { i5__s4 = *i; i += 1; } else { i5__s4 = i0__s4; }
      const uint8_t* i6__s4;
      if (6 < k) { i6__s4 = *i; i += 1; } else { i6__s4 = i0__s4; }
      const uint8_t* i7__s4;
      if (7 < k) { i7__s4 = *i; i += 1; } else { i7__s4 = i0__s4; }
      const uint8_t* i8__s4;
      if (8 < k) { i8__s4 = *i; i += 1; } else { i8__s4 = i0__s4; }
      i0__s4 = (const uint8_t*) ((uintptr_t) i0__s4 + input_offset);
      i1__s4 = (const uint8_t*) ((uintptr_t) i1__s4 + input_offset);
      i2__s4 = (const uint8_t*) ((uintptr_t) i2__s4 + input_offset);
      i3__s4 = (const uint8_t*) ((uintptr_t) i3__s4 + input_offset);
      i4__s4 = (const uint8_t*) ((uintptr_t) i4__s4 + input_offset);
      i5__s4 = (const uint8_t*) ((uintptr_t) i5__s4 + input_offset);
      i6__s4 = (const uint8_t*) ((uintptr_t) i6__s4 + input_offset);
      i7__s4 = (const uint8_t*) ((uintptr_t) i7__s4 + input_offset);
      i8__s4 = (const uint8_t*) ((uintptr_t) i8__s4 + input_offset);

      uint8_t* o__s4 = (uint8_t*) output;
      size_t c__s4 = channels;
      for (; c__s4 >= 128; c__s4 -= 128) {
        xnn_simd_u8_t vi0;
        qcp_p_xnn_loadu_u8(&vi0, i0__s4); i0__s4 += 128;
        xnn_simd_u8_t vi1;
        qcp_p_xnn_loadu_u8(&vi1, i1__s4); i1__s4 += 128;
        xnn_simd_u8_t vi2;
        qcp_p_xnn_loadu_u8(&vi2, i2__s4); i2__s4 += 128;
        xnn_simd_u8_t vi3;
        qcp_p_xnn_loadu_u8(&vi3, i3__s4); i3__s4 += 128;
        xnn_simd_u8_t vi4;
        qcp_p_xnn_loadu_u8(&vi4, i4__s4); i4__s4 += 128;
        xnn_simd_u8_t vi5;
        qcp_p_xnn_loadu_u8(&vi5, i5__s4); i5__s4 += 128;
        xnn_simd_u8_t vi6;
        qcp_p_xnn_loadu_u8(&vi6, i6__s4); i6__s4 += 128;
        xnn_simd_u8_t vi7;
        qcp_p_xnn_loadu_u8(&vi7, i7__s4); i7__s4 += 128;
        xnn_simd_u8_t vi8;
        qcp_p_xnn_loadu_u8(&vi8, i8__s4); i8__s4 += 128;
        xnn_simd_u8_t vprev;
        qcp_p_xnn_loadu_u8(&vprev, o__s4);

        xnn_simd_u8_t vmax018;
        HVX_Vector qcpv_t7;
        qcp_p_xnn_max_u8(&qcpv_t7, &vi0, &vi1);
        qcp_p_xnn_max_u8(&vmax018, &qcpv_t7, &vi8);
        xnn_simd_u8_t vmax23;
        qcp_p_xnn_max_u8(&vmax23, &vi2, &vi3);
        xnn_simd_u8_t vmax45;
        qcp_p_xnn_max_u8(&vmax45, &vi4, &vi5);
        xnn_simd_u8_t vmax67;
        qcp_p_xnn_max_u8(&vmax67, &vi6, &vi7);

        xnn_simd_u8_t vmax2345;
        qcp_p_xnn_max_u8(&vmax2345, &vmax23, &vmax45);
        xnn_simd_u8_t vmax01678;
        qcp_p_xnn_max_u8(&vmax01678, &vmax018, &vmax67);
        xnn_simd_u8_t vmax012345678;
        qcp_p_xnn_max_u8(&vmax012345678, &vmax2345, &vmax01678);

        xnn_simd_u8_t vacc;
        qcp_p_xnn_max_u8(&vacc, &vprev, &vmax012345678);

        HVX_Vector qcpv_t8;
        qcp_p_xnn_min_u8(&qcpv_t8, &vacc, &vmax);
        qcp_p_copy_HVX_Vector(&vacc, &qcpv_t8);

        ; /* R55 removed: vacc = xnn_pre_store_impl(vacc); */

        qcp_p_xnn_storeu_u8(o__s4, &vacc); o__s4 += 128;
      }
      if (c__s4 > 0) {
        xnn_simd_u8_t vi0;
        qcp_p_xnn_load_tail_u8(&vi0, i0__s4, c__s4);
        xnn_simd_u8_t vi1;
        qcp_p_xnn_load_tail_u8(&vi1, i1__s4, c__s4);
        xnn_simd_u8_t vi2;
        qcp_p_xnn_load_tail_u8(&vi2, i2__s4, c__s4);
        xnn_simd_u8_t vi3;
        qcp_p_xnn_load_tail_u8(&vi3, i3__s4, c__s4);
        xnn_simd_u8_t vi4;
        qcp_p_xnn_load_tail_u8(&vi4, i4__s4, c__s4);
        xnn_simd_u8_t vi5;
        qcp_p_xnn_load_tail_u8(&vi5, i5__s4, c__s4);
        xnn_simd_u8_t vi6;
        qcp_p_xnn_load_tail_u8(&vi6, i6__s4, c__s4);
        xnn_simd_u8_t vi7;
        qcp_p_xnn_load_tail_u8(&vi7, i7__s4, c__s4);
        xnn_simd_u8_t vi8;
        qcp_p_xnn_load_tail_u8(&vi8, i8__s4, c__s4);
        xnn_simd_u8_t vprev;
        qcp_p_xnn_load_tail_safe_u8(&vprev, o__s4, c__s4);

        xnn_simd_u8_t vmax018;
        HVX_Vector qcpv_t9;
        qcp_p_xnn_max_u8(&qcpv_t9, &vi0, &vi1);
        qcp_p_xnn_max_u8(&vmax018, &qcpv_t9, &vi8);
        xnn_simd_u8_t vmax23;
        qcp_p_xnn_max_u8(&vmax23, &vi2, &vi3);
        xnn_simd_u8_t vmax45;
        qcp_p_xnn_max_u8(&vmax45, &vi4, &vi5);
        xnn_simd_u8_t vmax67;
        qcp_p_xnn_max_u8(&vmax67, &vi6, &vi7);

        xnn_simd_u8_t vmax2345;
        qcp_p_xnn_max_u8(&vmax2345, &vmax23, &vmax45);
        xnn_simd_u8_t vmax01678;
        qcp_p_xnn_max_u8(&vmax01678, &vmax018, &vmax67);
        xnn_simd_u8_t vmax012345678;
        qcp_p_xnn_max_u8(&vmax012345678, &vmax2345, &vmax01678);

        xnn_simd_u8_t vacc;
        qcp_p_xnn_max_u8(&vacc, &vprev, &vmax012345678);

        HVX_Vector qcpv_t10;
        qcp_p_xnn_min_u8(&qcpv_t10, &vacc, &vmax);
        qcp_p_copy_HVX_Vector(&vacc, &qcpv_t10);

        ; /* R55 removed: vacc = xnn_pre_store_impl(vacc); */

        qcp_p_xnn_store_tail_u8(o__s4, &vacc, c__s4);
      }
    }

    input = (const uint8_t**) ((uintptr_t) input + input_increment);
    input_offset += input_pixel_stride;
    output = (uint8_t*) ((uintptr_t) output + output_increment);
    output_pixels -= 1;  /* R15: moved from the do-while condition */
  } while (output_pixels != 0);
}
