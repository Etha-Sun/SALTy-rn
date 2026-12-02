// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/qs8-f32-vcvt/avx2.c.in
//   Generator: tools/xngen
//
// Copyright 2021 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <immintrin.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vcvt.h"


void xnn_qs8_f32_vcvt_ukernel__avx2_u16(
    size_t batch,
    const int8_t* input,
    float* output,
    const struct xnn_qs8_f32_cvt_params* restrict params) XNN_OOB_READS
{
  assert(batch != 0);
  assert(batch % sizeof(int8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  __m256i vzero_point;
  qcpo__mm256_set1_epi32(&vzero_point, params->scalar.zero_point);
  __m256 vscale;
  qcpo__mm256_set1_ps(&vscale, params->scalar.scale);
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  for (; batch >= 16 * sizeof(int8_t); batch -= 16 * sizeof(int8_t)) {
    __m128i qcpv_h1;
    qcpo__mm_loadl_epi64(&qcpv_h1, (const __m128i*) input);
    __m256i vx01234567;
    qcpo__mm256_cvtepi8_epi32(&vx01234567, &qcpv_h1);
    __m128i qcpv_h2;
    qcpo__mm_loadl_epi64(&qcpv_h2, (const __m128i*) (input + 8));
    __m256i vx89ABCDEF;
    qcpo__mm256_cvtepi8_epi32(&vx89ABCDEF, &qcpv_h2);
    input += 16;

    {
      __m256i qcpv_t1;
      qcpo__mm256_sub_epi32(&qcpv_t1, &vx01234567, &vzero_point);
      qcp_copy___m256i(&vx01234567, &qcpv_t1);
    }
    {
      __m256i qcpv_t2;
      qcpo__mm256_sub_epi32(&qcpv_t2, &vx89ABCDEF, &vzero_point);
      qcp_copy___m256i(&vx89ABCDEF, &qcpv_t2);
    }

    __m256 vy01234567;
    qcpo__mm256_cvtepi32_ps(&vy01234567, &vx01234567);
    __m256 vy89ABCDEF;
    qcpo__mm256_cvtepi32_ps(&vy89ABCDEF, &vx89ABCDEF);

    {
      __m256 qcpv_t3;
      qcpo__mm256_mul_ps(&qcpv_t3, &vy01234567, &vscale);
      qcp_copy___m256(&vy01234567, &qcpv_t3);
    }
    {
      __m256 qcpv_t4;
      qcpo__mm256_mul_ps(&qcpv_t4, &vy89ABCDEF, &vscale);
      qcp_copy___m256(&vy89ABCDEF, &qcpv_t4);
    }

    qcpo__mm256_storeu_ps(output, &vy01234567);
    qcpo__mm256_storeu_ps(output + 8, &vy89ABCDEF);
    output += 16;
  }
  for (; batch >= 8 * sizeof(int8_t); batch -= 8 * sizeof(int8_t)) {
    __m128i qcpv_h3;
    qcpo__mm_loadl_epi64(&qcpv_h3, (const __m128i*) input);
    __m256i vx;
    qcpo__mm256_cvtepi8_epi32(&vx, &qcpv_h3);
    {
      __m256i qcpv_t5;
      qcpo__mm256_sub_epi32(&qcpv_t5, &vx, &vzero_point);
      qcp_copy___m256i(&vx, &qcpv_t5);
    }
    input += 8;

    __m256 vy;
    qcpo__mm256_cvtepi32_ps(&vy, &vx);
    {
      __m256 qcpv_t6;
      qcpo__mm256_mul_ps(&qcpv_t6, &vy, &vscale);
      qcp_copy___m256(&vy, &qcpv_t6);
    }

    qcpo__mm256_storeu_ps(output, &vy);
    output += 8;
  }
  if XNN_UNLIKELY(batch != 0) {
    assert(batch >= 1 * sizeof(int8_t));
    assert(batch <= 7 * sizeof(int8_t));

    __m128i qcpv_h4;
    qcpo__mm_loadl_epi64(&qcpv_h4, (const __m128i*) input);
    __m256i vx;
    qcpo__mm256_cvtepi8_epi32(&vx, &qcpv_h4);
    {
      __m256i qcpv_t7;
      qcpo__mm256_sub_epi32(&qcpv_t7, &vx, &vzero_point);
      qcp_copy___m256i(&vx, &qcpv_t7);
    }

    __m256 vy;
    qcpo__mm256_cvtepi32_ps(&vy, &vx);
    {
      __m256 qcpv_t8;
      qcpo__mm256_mul_ps(&qcpv_t8, &vy, &vscale);
      qcp_copy___m256(&vy, &qcpv_t8);
    }

    __m128 vy_lo;
    qcpo__mm256_castps256_ps128(&vy_lo, &vy);
    if (batch & (4 * sizeof(int8_t))) {
      qcpo__mm_storeu_ps(output, &vy_lo);
      qcpo__mm256_extractf128_ps(&vy_lo, &vy, 1);
      output += 4;
    }
    if (batch & (2 * sizeof(int8_t))) {
      qcpo__mm_storel_pi((__m64*) output, &vy_lo);
      __m128 qcpv_dup1;
      qcp_copy___m128(&qcpv_dup1, &vy_lo);
      {
        __m128 qcpv_t9;
        qcpo__mm_movehl_ps(&qcpv_t9, &vy_lo, &qcpv_dup1);
        qcp_copy___m128(&vy_lo, &qcpv_t9);
      }
      output += 2;
    }
    if (batch & (1 * sizeof(int8_t))) {
      qcpo__mm_store_ss(output, &vy_lo);
    }
  }
}
