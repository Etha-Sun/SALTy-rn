// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-ibilinear/sse.c.in
//   Generator: tools/xngen
//
// Copyright 2019 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <immintrin.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/ibilinear.h"


void xnn_f32_ibilinear_ukernel__sse_u8(
    size_t output_pixels,
    size_t channels,
    const float** restrict input,
    size_t input_offset,
    const float* restrict weights,
    float* restrict output,
    size_t output_increment) XNN_OOB_READS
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

    __m128 qcpv_h1;
    qcpo__mm_undefined_ps(&qcpv_h1);
    __m128 valphahv;
    qcpo__mm_loadl_pi(&valphahv, &qcpv_h1, (const __m64*) weights);
    __m128 qcpv_dup1;
    qcp_copy___m128(&qcpv_dup1, &valphahv);
    {
      __m128 qcpv_t1;
      qcpo__mm_unpacklo_ps(&qcpv_t1, &valphahv, &qcpv_dup1);
      qcp_copy___m128(&valphahv, &qcpv_t1);
    }
    __m128 qcpv_dup2;
    qcp_copy___m128(&qcpv_dup2, &valphahv);
    __m128 valphah;
    qcpo__mm_movelh_ps(&valphah, &valphahv, &qcpv_dup2);
    __m128 qcpv_dup3;
    qcp_copy___m128(&qcpv_dup3, &valphahv);
    __m128 valphav;
    qcpo__mm_movehl_ps(&valphav, &valphahv, &qcpv_dup3);
    weights += 2;

    size_t c = channels;
    for (; c >= 8 * sizeof(float); c -= 8 * sizeof(float)) {
      __m128 vtl0123;
      qcpo__mm_loadu_ps(&vtl0123, i0);
      __m128 vtr0123;
      qcpo__mm_loadu_ps(&vtr0123, i1);
      __m128 vbl0123;
      qcpo__mm_loadu_ps(&vbl0123, i2);
      __m128 vbr0123;
      qcpo__mm_loadu_ps(&vbr0123, i3);
      __m128 vtl4567;
      qcpo__mm_loadu_ps(&vtl4567, i0 + 4);
      __m128 vtr4567;
      qcpo__mm_loadu_ps(&vtr4567, i1 + 4);
      __m128 vbl4567;
      qcpo__mm_loadu_ps(&vbl4567, i2 + 4);
      __m128 vbr4567;
      qcpo__mm_loadu_ps(&vbr4567, i3 + 4);
      i0 += 8;
      i1 += 8;
      i2 += 8;
      i3 += 8;

      __m128 vtd0123;
      qcpo__mm_sub_ps(&vtd0123, &vtr0123, &vtl0123);
      __m128 vbd0123;
      qcpo__mm_sub_ps(&vbd0123, &vbr0123, &vbl0123);
      __m128 vtd4567;
      qcpo__mm_sub_ps(&vtd4567, &vtr4567, &vtl4567);
      __m128 vbd4567;
      qcpo__mm_sub_ps(&vbd4567, &vbr4567, &vbl4567);

      __m128 qcpv_h2;
      qcpo__mm_mul_ps(&qcpv_h2, &vtd0123, &valphah);
      __m128 vt0123;
      qcpo__mm_add_ps(&vt0123, &vtl0123, &qcpv_h2);
      __m128 qcpv_h3;
      qcpo__mm_mul_ps(&qcpv_h3, &vbd0123, &valphah);
      __m128 vb0123;
      qcpo__mm_add_ps(&vb0123, &vbl0123, &qcpv_h3);
      __m128 qcpv_h4;
      qcpo__mm_mul_ps(&qcpv_h4, &vtd4567, &valphah);
      __m128 vt4567;
      qcpo__mm_add_ps(&vt4567, &vtl4567, &qcpv_h4);
      __m128 qcpv_h5;
      qcpo__mm_mul_ps(&qcpv_h5, &vbd4567, &valphah);
      __m128 vb4567;
      qcpo__mm_add_ps(&vb4567, &vbl4567, &qcpv_h5);

      __m128 vd0123;
      qcpo__mm_sub_ps(&vd0123, &vb0123, &vt0123);
      __m128 vd4567;
      qcpo__mm_sub_ps(&vd4567, &vb4567, &vt4567);

      __m128 qcpv_h6;
      qcpo__mm_mul_ps(&qcpv_h6, &vd0123, &valphav);
      __m128 vo0123;
      qcpo__mm_add_ps(&vo0123, &vt0123, &qcpv_h6);
      __m128 qcpv_h7;
      qcpo__mm_mul_ps(&qcpv_h7, &vd4567, &valphav);
      __m128 vo4567;
      qcpo__mm_add_ps(&vo4567, &vt4567, &qcpv_h7);

      qcpo__mm_storeu_ps(output, &vo0123);
      qcpo__mm_storeu_ps(output + 4, &vo4567);
      output += 8;
    }
    for (; c >= 4 * sizeof(float); c -= 4 * sizeof(float)) {
      __m128 vtl0123;
      qcpo__mm_loadu_ps(&vtl0123, i0);
      __m128 vtr0123;
      qcpo__mm_loadu_ps(&vtr0123, i1);
      __m128 vbl0123;
      qcpo__mm_loadu_ps(&vbl0123, i2);
      __m128 vbr0123;
      qcpo__mm_loadu_ps(&vbr0123, i3);
      i0 += 4;
      i1 += 4;
      i2 += 4;
      i3 += 4;

      __m128 vtd0123;
      qcpo__mm_sub_ps(&vtd0123, &vtr0123, &vtl0123);
      __m128 vbd0123;
      qcpo__mm_sub_ps(&vbd0123, &vbr0123, &vbl0123);

      __m128 qcpv_h8;
      qcpo__mm_mul_ps(&qcpv_h8, &vtd0123, &valphah);
      __m128 vt0123;
      qcpo__mm_add_ps(&vt0123, &vtl0123, &qcpv_h8);
      __m128 qcpv_h9;
      qcpo__mm_mul_ps(&qcpv_h9, &vbd0123, &valphah);
      __m128 vb0123;
      qcpo__mm_add_ps(&vb0123, &vbl0123, &qcpv_h9);

      __m128 vd0123;
      qcpo__mm_sub_ps(&vd0123, &vb0123, &vt0123);

      __m128 qcpv_h10;
      qcpo__mm_mul_ps(&qcpv_h10, &vd0123, &valphav);
      __m128 vo0123;
      qcpo__mm_add_ps(&vo0123, &vt0123, &qcpv_h10);

      qcpo__mm_storeu_ps(output, &vo0123);
      output += 4;
    }
    if XNN_UNLIKELY(c != 0) {
      __m128 vtl0123;
      qcpo__mm_loadu_ps(&vtl0123, i0);
      __m128 vtr0123;
      qcpo__mm_loadu_ps(&vtr0123, i1);
      __m128 vbl0123;
      qcpo__mm_loadu_ps(&vbl0123, i2);
      __m128 vbr0123;
      qcpo__mm_loadu_ps(&vbr0123, i3);

      __m128 vtd0123;
      qcpo__mm_sub_ps(&vtd0123, &vtr0123, &vtl0123);
      __m128 vbd0123;
      qcpo__mm_sub_ps(&vbd0123, &vbr0123, &vbl0123);

      __m128 qcpv_h11;
      qcpo__mm_mul_ps(&qcpv_h11, &vtd0123, &valphah);
      __m128 vt0123;
      qcpo__mm_add_ps(&vt0123, &vtl0123, &qcpv_h11);
      __m128 qcpv_h12;
      qcpo__mm_mul_ps(&qcpv_h12, &vbd0123, &valphah);
      __m128 vb0123;
      qcpo__mm_add_ps(&vb0123, &vbl0123, &qcpv_h12);

      __m128 vd0123;
      qcpo__mm_sub_ps(&vd0123, &vb0123, &vt0123);

      __m128 qcpv_h13;
      qcpo__mm_mul_ps(&qcpv_h13, &vd0123, &valphav);
      __m128 vo0123;
      qcpo__mm_add_ps(&vo0123, &vt0123, &qcpv_h13);

      if (c & (2 * sizeof(float))) {
        qcpo__mm_storel_pi((__m64*) output, &vo0123);
        __m128 qcpv_dup4;
        qcp_copy___m128(&qcpv_dup4, &vo0123);
        {
          __m128 qcpv_t2;
          qcpo__mm_movehl_ps(&qcpv_t2, &vo0123, &qcpv_dup4);
          qcp_copy___m128(&vo0123, &qcpv_t2);
        }
        output += 2;
      }
      if (c & (1 * sizeof(float))) {
        qcpo__mm_store_ss(output, &vo0123);
        output += 1;
      }
    }

    output = (float*) ((uintptr_t) output + output_increment);
    output_pixels -= 1;  /* R15: moved from the do-while condition */
  } while (output_pixels != 0);
}
