#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2025 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
//
// RVV (LMUL=2, SEW=8) counterpart of xnn_u8_maxpool_minmax_ukernel_9p__sse2_u16.
// It keeps the structure of the x86 kernel: the first pass reads 9 pointers and
// stores the clamped maximum, every later pass reads up to 9 more pointers and
// maximises them into the previous output.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/maxpool.h"

void xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v(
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

  const uint8_t output_min = params->scalar.min;
  const uint8_t output_max = params->scalar.max;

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
    do {
      const size_t n = __riscv_vsetvl_e8m2(c);

      vuint8m2_t vi0;
      qcp_p_vle8_v_u8m2(&vi0, i0, n); i0 += n;
      vuint8m2_t vi1;
      qcp_p_vle8_v_u8m2(&vi1, i1, n); i1 += n;
      vuint8m2_t vi2;
      qcp_p_vle8_v_u8m2(&vi2, i2, n); i2 += n;
      vuint8m2_t vi3;
      qcp_p_vle8_v_u8m2(&vi3, i3, n); i3 += n;
      vuint8m2_t vi4;
      qcp_p_vle8_v_u8m2(&vi4, i4, n); i4 += n;
      vuint8m2_t vi5;
      qcp_p_vle8_v_u8m2(&vi5, i5, n); i5 += n;
      vuint8m2_t vi6;
      qcp_p_vle8_v_u8m2(&vi6, i6, n); i6 += n;
      vuint8m2_t vi7;
      qcp_p_vle8_v_u8m2(&vi7, i7, n); i7 += n;
      vuint8m2_t vi8;
      qcp_p_vle8_v_u8m2(&vi8, i8, n); i8 += n;

      vuint8m2_t vmax018;
      vuint8m2_t qcpv_t1;
      qcp_p_vmaxu_vv_u8m2(&qcpv_t1, &vi0, &vi1, n);
      qcp_p_vmaxu_vv_u8m2(&vmax018, &qcpv_t1, &vi8, n);
      vuint8m2_t vmax23;
      qcp_p_vmaxu_vv_u8m2(&vmax23, &vi2, &vi3, n);
      vuint8m2_t vmax45;
      qcp_p_vmaxu_vv_u8m2(&vmax45, &vi4, &vi5, n);
      vuint8m2_t vmax67;
      qcp_p_vmaxu_vv_u8m2(&vmax67, &vi6, &vi7, n);

      vuint8m2_t vmax2345;
      qcp_p_vmaxu_vv_u8m2(&vmax2345, &vmax23, &vmax45, n);
      vuint8m2_t vmax01678;
      qcp_p_vmaxu_vv_u8m2(&vmax01678, &vmax018, &vmax67, n);
      vuint8m2_t vacc;
      qcp_p_vmaxu_vv_u8m2(&vacc, &vmax2345, &vmax01678, n);

      vuint8m2_t qcpv_t2;
      qcp_p_vmaxu_vx_u8m2(&qcpv_t2, &vacc, output_min, n);
      qcp_p_copy_vuint8m2_t(&vacc, &qcpv_t2);
      vuint8m2_t qcpv_t3;
      qcp_p_vminu_vx_u8m2(&qcpv_t3, &vacc, output_max, n);
      qcp_p_copy_vuint8m2_t(&vacc, &qcpv_t3);

      qcp_p_vse8_v_u8m2(o, &vacc, n); o += n;

      c -= n;
    } while (c != 0);

    // Passes 1 - n: Max more inputs to the output.
    for (ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9; k > 0; k -= 9) {
      const uint8_t* j0 = *i; i += 1;
      const uint8_t* j1;
      if (1 < k) { j1 = *i; i += 1; } else { j1 = j0; }
      const uint8_t* j2;
      if (2 < k) { j2 = *i; i += 1; } else { j2 = j0; }
      const uint8_t* j3;
      if (3 < k) { j3 = *i; i += 1; } else { j3 = j0; }
      const uint8_t* j4;
      if (4 < k) { j4 = *i; i += 1; } else { j4 = j0; }
      const uint8_t* j5;
      if (5 < k) { j5 = *i; i += 1; } else { j5 = j0; }
      const uint8_t* j6;
      if (6 < k) { j6 = *i; i += 1; } else { j6 = j0; }
      const uint8_t* j7;
      if (7 < k) { j7 = *i; i += 1; } else { j7 = j0; }
      const uint8_t* j8;
      if (8 < k) { j8 = *i; i += 1; } else { j8 = j0; }
      j0 = (const uint8_t*) ((uintptr_t) j0 + input_offset);
      j1 = (const uint8_t*) ((uintptr_t) j1 + input_offset);
      j2 = (const uint8_t*) ((uintptr_t) j2 + input_offset);
      j3 = (const uint8_t*) ((uintptr_t) j3 + input_offset);
      j4 = (const uint8_t*) ((uintptr_t) j4 + input_offset);
      j5 = (const uint8_t*) ((uintptr_t) j5 + input_offset);
      j6 = (const uint8_t*) ((uintptr_t) j6 + input_offset);
      j7 = (const uint8_t*) ((uintptr_t) j7 + input_offset);
      j8 = (const uint8_t*) ((uintptr_t) j8 + input_offset);

      uint8_t* p = (uint8_t*) output;
      size_t d = channels;
      do {
        const size_t n = __riscv_vsetvl_e8m2(d);

        vuint8m2_t vi0;
        qcp_p_vle8_v_u8m2(&vi0, j0, n); j0 += n;
        vuint8m2_t vi1;
        qcp_p_vle8_v_u8m2(&vi1, j1, n); j1 += n;
        vuint8m2_t vi2;
        qcp_p_vle8_v_u8m2(&vi2, j2, n); j2 += n;
        vuint8m2_t vi3;
        qcp_p_vle8_v_u8m2(&vi3, j3, n); j3 += n;
        vuint8m2_t vi4;
        qcp_p_vle8_v_u8m2(&vi4, j4, n); j4 += n;
        vuint8m2_t vi5;
        qcp_p_vle8_v_u8m2(&vi5, j5, n); j5 += n;
        vuint8m2_t vi6;
        qcp_p_vle8_v_u8m2(&vi6, j6, n); j6 += n;
        vuint8m2_t vi7;
        qcp_p_vle8_v_u8m2(&vi7, j7, n); j7 += n;
        vuint8m2_t vi8;
        qcp_p_vle8_v_u8m2(&vi8, j8, n); j8 += n;
        vuint8m2_t vprev;
        qcp_p_vle8_v_u8m2(&vprev, (const uint8_t*) p, n);

        vuint8m2_t vmax018;
        vuint8m2_t qcpv_t4;
        qcp_p_vmaxu_vv_u8m2(&qcpv_t4, &vi0, &vi1, n);
        qcp_p_vmaxu_vv_u8m2(&vmax018, &qcpv_t4, &vi8, n);
        vuint8m2_t vmax23;
        qcp_p_vmaxu_vv_u8m2(&vmax23, &vi2, &vi3, n);
        vuint8m2_t vmax45;
        qcp_p_vmaxu_vv_u8m2(&vmax45, &vi4, &vi5, n);
        vuint8m2_t vmax67;
        qcp_p_vmaxu_vv_u8m2(&vmax67, &vi6, &vi7, n);

        vuint8m2_t vmax2345;
        qcp_p_vmaxu_vv_u8m2(&vmax2345, &vmax23, &vmax45, n);
        vuint8m2_t vmax01678;
        qcp_p_vmaxu_vv_u8m2(&vmax01678, &vmax018, &vmax67, n);
        vuint8m2_t vmax012345678;
        qcp_p_vmaxu_vv_u8m2(&vmax012345678, &vmax2345, &vmax01678, n);

        vuint8m2_t vacc;
        qcp_p_vmaxu_vv_u8m2(&vacc, &vprev, &vmax012345678, n);

        vuint8m2_t qcpv_t5;
        qcp_p_vminu_vx_u8m2(&qcpv_t5, &vacc, output_max, n);
        qcp_p_copy_vuint8m2_t(&vacc, &qcpv_t5);

        qcp_p_vse8_v_u8m2(p, &vacc, n); p += n;

        d -= n;
      } while (d != 0);
    }

    input = (const uint8_t**) ((uintptr_t) input + input_increment);
    input_offset += input_pixel_stride;
    output = (uint8_t*) ((uintptr_t) output + output_increment);
    output_pixels -= 1;  /* R15: moved from the do-while condition */
  } while (output_pixels != 0);
}
