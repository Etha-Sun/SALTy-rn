// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-vmulcaddc/sse.c.in
//   Generator: tools/xngen
//
// Copyright 2019 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <xmmintrin.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vmulcaddc.h"


void xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x(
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

  __m128 vmin;
  qcpo__mm_set1_ps(&vmin, params->scalar.min);
  __m128 vmax;
  qcpo__mm_set1_ps(&vmax, params->scalar.max);
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  while (1) {
    if XNN_UNPREDICTABLE(rows < 2) {
      i1 = i0;
      o1 = o0;
    }

    const float* w = weights;
    size_t c = channels;
    for (; c >= 4 * sizeof(float); c -= 4 * sizeof(float)) {
      __m128 vscale0123;
      qcpo__mm_load_ps(&vscale0123, w);

      __m128 vacc0x0123;
      qcpo__mm_loadu_ps(&vacc0x0123, i0);
      i0 += 4;
      __m128 vacc1x0123;
      qcpo__mm_loadu_ps(&vacc1x0123, i1);
      i1 += 4;

      {
        __m128 qcpv_t1;
        qcpo__mm_mul_ps(&qcpv_t1, &vacc0x0123, &vscale0123);
        qcp_copy___m128(&vacc0x0123, &qcpv_t1);
      }
      {
        __m128 qcpv_t2;
        qcpo__mm_mul_ps(&qcpv_t2, &vacc1x0123, &vscale0123);
        qcp_copy___m128(&vacc1x0123, &qcpv_t2);
      }

      __m128 vbias0123;
      qcpo__mm_load_ps(&vbias0123, w + 4);

      {
        __m128 qcpv_t3;
        qcpo__mm_add_ps(&qcpv_t3, &vacc0x0123, &vbias0123);
        qcp_copy___m128(&vacc0x0123, &qcpv_t3);
      }
      {
        __m128 qcpv_t4;
        qcpo__mm_add_ps(&qcpv_t4, &vacc1x0123, &vbias0123);
        qcp_copy___m128(&vacc1x0123, &qcpv_t4);
      }

      {
        __m128 qcpv_t5;
        qcpo__mm_max_ps(&qcpv_t5, &vacc0x0123, &vmin);
        qcp_copy___m128(&vacc0x0123, &qcpv_t5);
      }
      {
        __m128 qcpv_t6;
        qcpo__mm_max_ps(&qcpv_t6, &vacc1x0123, &vmin);
        qcp_copy___m128(&vacc1x0123, &qcpv_t6);
      }

      {
        __m128 qcpv_t7;
        qcpo__mm_min_ps(&qcpv_t7, &vacc0x0123, &vmax);
        qcp_copy___m128(&vacc0x0123, &qcpv_t7);
      }
      {
        __m128 qcpv_t8;
        qcpo__mm_min_ps(&qcpv_t8, &vacc1x0123, &vmax);
        qcp_copy___m128(&vacc1x0123, &qcpv_t8);
      }

      qcpo__mm_storeu_ps(o0, &vacc0x0123);
      o0 += 4;
      qcpo__mm_storeu_ps(o1, &vacc1x0123);
      o1 += 4;

      w += 8;
    }
    if XNN_UNLIKELY(c != 0) {
      __m128 vscale0123;
      qcpo__mm_load_ps(&vscale0123, w);

      __m128 vacc0x0123;
      qcpo__mm_loadu_ps(&vacc0x0123, i0);
      i0 = (const float*) ((uintptr_t) i0 + c);
      __m128 vacc1x0123;
      qcpo__mm_loadu_ps(&vacc1x0123, i1);
      i1 = (const float*) ((uintptr_t) i1 + c);

      {
        __m128 qcpv_t9;
        qcpo__mm_mul_ps(&qcpv_t9, &vacc0x0123, &vscale0123);
        qcp_copy___m128(&vacc0x0123, &qcpv_t9);
      }
      {
        __m128 qcpv_t10;
        qcpo__mm_mul_ps(&qcpv_t10, &vacc1x0123, &vscale0123);
        qcp_copy___m128(&vacc1x0123, &qcpv_t10);
      }

      __m128 vbias0123;
      qcpo__mm_load_ps(&vbias0123, w + 4);

      {
        __m128 qcpv_t11;
        qcpo__mm_add_ps(&qcpv_t11, &vacc0x0123, &vbias0123);
        qcp_copy___m128(&vacc0x0123, &qcpv_t11);
      }
      {
        __m128 qcpv_t12;
        qcpo__mm_add_ps(&qcpv_t12, &vacc1x0123, &vbias0123);
        qcp_copy___m128(&vacc1x0123, &qcpv_t12);
      }

      {
        __m128 qcpv_t13;
        qcpo__mm_max_ps(&qcpv_t13, &vacc0x0123, &vmin);
        qcp_copy___m128(&vacc0x0123, &qcpv_t13);
      }
      {
        __m128 qcpv_t14;
        qcpo__mm_max_ps(&qcpv_t14, &vacc1x0123, &vmin);
        qcp_copy___m128(&vacc1x0123, &qcpv_t14);
      }

      {
        __m128 qcpv_t15;
        qcpo__mm_min_ps(&qcpv_t15, &vacc0x0123, &vmax);
        qcp_copy___m128(&vacc0x0123, &qcpv_t15);
      }
      {
        __m128 qcpv_t16;
        qcpo__mm_min_ps(&qcpv_t16, &vacc1x0123, &vmax);
        qcp_copy___m128(&vacc1x0123, &qcpv_t16);
      }

      if (c & (2 * sizeof(float))) {
        qcpo__mm_storel_pi((__m64*) o0, &vacc0x0123);
        qcpo__mm_storel_pi((__m64*) o1, &vacc1x0123);

        __m128 qcpv_dup1;
        qcp_copy___m128(&qcpv_dup1, &vacc0x0123);
        {
          __m128 qcpv_t17;
          qcpo__mm_movehl_ps(&qcpv_t17, &vacc0x0123, &qcpv_dup1);
          qcp_copy___m128(&vacc0x0123, &qcpv_t17);
        }
        __m128 qcpv_dup2;
        qcp_copy___m128(&qcpv_dup2, &vacc1x0123);
        {
          __m128 qcpv_t18;
          qcpo__mm_movehl_ps(&qcpv_t18, &vacc1x0123, &qcpv_dup2);
          qcp_copy___m128(&vacc1x0123, &qcpv_t18);
        }

        o0 += 2;
        o1 += 2;
      }
      if (c & (1 * sizeof(float))) {
        qcpo__mm_store_ss(o0, &vacc0x0123);
        qcpo__mm_store_ss(o1, &vacc1x0123);

        o0 += 1;
        o1 += 1;
      }
    }
    i0 = (const float*) ((uintptr_t) i0 + input_increment);
    o0 = (float*) ((uintptr_t) o0 + output_increment);
    i1 = (const float*) ((uintptr_t) i1 + input_increment);
    o1 = (float*) ((uintptr_t) o1 + output_increment);
    rows = doz(rows, 2);
    if (!(rows != 0)) break;  /* R58: moved from the do-while condition */
  }
}
