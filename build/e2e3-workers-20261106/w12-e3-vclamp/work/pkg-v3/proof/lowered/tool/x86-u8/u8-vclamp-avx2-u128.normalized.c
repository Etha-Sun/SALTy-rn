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
#include "src/xnnpack/unaligned.h"
#include "src/xnnpack/vunary.h"


void xnn_u8_vclamp_ukernel__avx2_u128(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const struct xnn_u8_minmax_params* restrict params) XNN_OOB_READS
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  __m256i voutput_min;
  qcpo__mm256_set1_epi8(&voutput_min, params->scalar.min);
  __m256i voutput_max;
  qcpo__mm256_set1_epi8(&voutput_max, params->scalar.max);
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;

  for (; batch >= 128; batch -= 128) {
    __m256i vacc0;
    qcpo__mm256_loadu_si256(&vacc0, (const __m256i*) input);
    __m256i vacc1;
    qcpo__mm256_loadu_si256(&vacc1, (const __m256i*) input + 1);
    __m256i vacc2;
    qcpo__mm256_loadu_si256(&vacc2, (const __m256i*) input + 2);
    __m256i vacc3;
    qcpo__mm256_loadu_si256(&vacc3, (const __m256i*) input + 3);
    input += 128;

    {
      __m256i qcpv_t1;
      qcpo__mm256_max_epu8(&qcpv_t1, &vacc0, &voutput_min);
      qcp_copy___m256i(&vacc0, &qcpv_t1);
    }
    {
      __m256i qcpv_t2;
      qcpo__mm256_max_epu8(&qcpv_t2, &vacc1, &voutput_min);
      qcp_copy___m256i(&vacc1, &qcpv_t2);
    }
    {
      __m256i qcpv_t3;
      qcpo__mm256_max_epu8(&qcpv_t3, &vacc2, &voutput_min);
      qcp_copy___m256i(&vacc2, &qcpv_t3);
    }
    {
      __m256i qcpv_t4;
      qcpo__mm256_max_epu8(&qcpv_t4, &vacc3, &voutput_min);
      qcp_copy___m256i(&vacc3, &qcpv_t4);
    }

    {
      __m256i qcpv_t5;
      qcpo__mm256_min_epu8(&qcpv_t5, &vacc0, &voutput_max);
      qcp_copy___m256i(&vacc0, &qcpv_t5);
    }
    {
      __m256i qcpv_t6;
      qcpo__mm256_min_epu8(&qcpv_t6, &vacc1, &voutput_max);
      qcp_copy___m256i(&vacc1, &qcpv_t6);
    }
    {
      __m256i qcpv_t7;
      qcpo__mm256_min_epu8(&qcpv_t7, &vacc2, &voutput_max);
      qcp_copy___m256i(&vacc2, &qcpv_t7);
    }
    {
      __m256i qcpv_t8;
      qcpo__mm256_min_epu8(&qcpv_t8, &vacc3, &voutput_max);
      qcp_copy___m256i(&vacc3, &qcpv_t8);
    }

    qcpo__mm256_storeu_si256((__m256i*) output, &vacc0);
    qcpo__mm256_storeu_si256((__m256i*) output + 1, &vacc1);
    qcpo__mm256_storeu_si256((__m256i*) output + 2, &vacc2);
    qcpo__mm256_storeu_si256((__m256i*) output + 3, &vacc3);
    output += 128;
  }
  for (; batch >= 32; batch -= 32) {
    __m256i vacc;
    qcpo__mm256_loadu_si256(&vacc, (const __m256i*) input);
    input += 32;

    {
      __m256i qcpv_t9;
      qcpo__mm256_max_epu8(&qcpv_t9, &vacc, &voutput_min);
      qcp_copy___m256i(&vacc, &qcpv_t9);
    }
    {
      __m256i qcpv_t10;
      qcpo__mm256_min_epu8(&qcpv_t10, &vacc, &voutput_max);
      qcp_copy___m256i(&vacc, &qcpv_t10);
    }

    qcpo__mm256_storeu_si256((__m256i*) output, &vacc);
    output += 32;
  }
  if (batch >= 16) {
    __m128i vacc;
    qcpo__mm_loadu_si128(&vacc, (const __m128i*) input);
    input += 16;

    __m128i qcpv_h1;
    qcpo__mm256_castsi256_si128(&qcpv_h1, &voutput_min);
    {
      __m128i qcpv_t11;
      qcpo__mm_max_epu8(&qcpv_t11, &vacc, &qcpv_h1);
      qcp_copy___m128i(&vacc, &qcpv_t11);
    }
    __m128i qcpv_h2;
    qcpo__mm256_castsi256_si128(&qcpv_h2, &voutput_max);
    {
      __m128i qcpv_t12;
      qcpo__mm_min_epu8(&qcpv_t12, &vacc, &qcpv_h2);
      qcp_copy___m128i(&vacc, &qcpv_t12);
    }

    qcpo__mm_storeu_si128((__m128i*) output, &vacc);
    output += 16;
    batch -= 16;
  }

  if XNN_UNLIKELY(batch != 0) {
    assert(batch >= 1 && batch <= 15);
    __m128i vacc;
    qcpo__mm_loadu_si128(&vacc, (const __m128i*) input);
    __m128i qcpv_h3;
    qcpo__mm256_castsi256_si128(&qcpv_h3, &voutput_min);
    {
      __m128i qcpv_t13;
      qcpo__mm_max_epu8(&qcpv_t13, &vacc, &qcpv_h3);
      qcp_copy___m128i(&vacc, &qcpv_t13);
    }
    __m128i qcpv_h4;
    qcpo__mm256_castsi256_si128(&qcpv_h4, &voutput_max);
    {
      __m128i qcpv_t14;
      qcpo__mm_min_epu8(&qcpv_t14, &vacc, &qcpv_h4);
      qcp_copy___m128i(&vacc, &qcpv_t14);
    }

    if (batch & 8) {
      qcpo__mm_storel_epi64((__m128i*) output, &vacc);
      output += 8;
      __m128i qcpv_dup1;
      qcp_copy___m128i(&qcpv_dup1, &vacc);
      {
        __m128i qcpv_t15;
        qcpo__mm_unpackhi_epi64(&qcpv_t15, &vacc, &qcpv_dup1);
        qcp_copy___m128i(&vacc, &qcpv_t15);
      }
    }
    if (batch & 4) {
      const int qcpv_h5 = qcpo__mm_cvtsi128_si32(&vacc);
      unaligned_store_u32(output, (uint32_t) qcpv_h5);
      output += 4;
      {
        __m128i qcpv_t16;
        qcpo__mm_srli_epi64(&qcpv_t16, &vacc, 32);
        qcp_copy___m128i(&vacc, &qcpv_t16);
      }
    }
    if (batch & 2) {
      const int qcpv_h6 = qcpo__mm_cvtsi128_si32(&vacc);
      unaligned_store_u16(output, (uint16_t) qcpv_h6);
      output += 2;
      {
        __m128i qcpv_t17;
        qcpo__mm_srli_epi32(&qcpv_t17, &vacc, 16);
        qcp_copy___m128i(&vacc, &qcpv_t17);
      }
    }
    if (batch & 1) {
      *output = (uint8_t) qcpo__mm_cvtsi128_si32(&vacc);
    }
  }
}
