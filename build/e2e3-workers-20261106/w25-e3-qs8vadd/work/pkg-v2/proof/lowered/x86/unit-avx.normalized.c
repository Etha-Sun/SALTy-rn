// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/qs8-vadd/avx2-mul32-ld64.c.in
//   Generator: tools/xngen
//
// Copyright 2020 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
void qcp_assert(int condition)
/*@ Require condition != 0 && emp
    Ensure emp */;
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef short int16_t;
typedef unsigned short uint16_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
typedef unsigned long long uintptr_t;
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef __m128i __m128i_u;


























/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34) used by the kernels: values copied from the original. */
struct xnn_qs8_add_minmax_params {
  struct {
    int8_t a_zero_point;
    int8_t b_zero_point;
    int32_t bias;
    int32_t a_multiplier;
    int32_t b_multiplier;
    int32_t shift;
    int16_t output_zero_point;
    int8_t output_min;
    int8_t output_max;
  } scalar;
};
void xnn_qs8_vadd_minmax_ukernel__avx2_mul32_ld64_u16(
    size_t batch,
    const int8_t* input_a,
    const int8_t* input_b,
    int8_t* output,
    const struct xnn_qs8_add_minmax_params* restrict params)
{
  qcp_assert(batch != 0);
  qcp_assert(batch % sizeof(int8_t) == 0);
  qcp_assert(input_a != ((void*)0));
  qcp_assert(input_b != ((void*)0));
  qcp_assert(output != ((void*)0));
  __m256i vbias;
  qcpo__mm256_set1_epi32(&vbias, params->scalar.bias);
  __m256i va_multiplier;
  qcpo__mm256_set1_epi32(&va_multiplier, params->scalar.a_multiplier);
  __m256i vb_multiplier;
  qcpo__mm256_set1_epi32(&vb_multiplier, params->scalar.b_multiplier);
  __m128i vshift;
  qcpo__mm_set1_epi64x(&vshift, params->scalar.shift);
  __m256i voutput_zero_point;
  qcpo__mm256_set1_epi16(&voutput_zero_point, params->scalar.output_zero_point);
  __m128i voutput_min;
  qcpo__mm_set1_epi8(&voutput_min, params->scalar.output_min);
  __m128i voutput_max;
  qcpo__mm_set1_epi8(&voutput_max, params->scalar.output_max);
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  for (; batch >= 16 * sizeof(int8_t); batch -= 16 * sizeof(int8_t)) {
    __m128i qcpv_h1;
    qcpo__mm_loadl_epi64(&qcpv_h1, (const __m128i*) input_a);
    __m256i va01234567;
    qcpo__mm256_cvtepi8_epi32(&va01234567, &qcpv_h1);
    __m128i qcpv_h2;
    qcpo__mm_loadl_epi64(&qcpv_h2, (const __m128i*) input_b);
    __m256i vb01234567;
    qcpo__mm256_cvtepi8_epi32(&vb01234567, &qcpv_h2);
    __m128i qcpv_h3;
    qcpo__mm_loadl_epi64(&qcpv_h3, (const __m128i*) (input_a + 8));
    __m256i va89ABCDEF;
    qcpo__mm256_cvtepi8_epi32(&va89ABCDEF, &qcpv_h3);
    __m128i qcpv_h4;
    qcpo__mm_loadl_epi64(&qcpv_h4, (const __m128i*) (input_b + 8));
    __m256i vb89ABCDEF;
    qcpo__mm256_cvtepi8_epi32(&vb89ABCDEF, &qcpv_h4);
    input_a += 16;
    input_b += 16;
    __m256i qcpv_h5;
    qcpo__mm256_mullo_epi32(&qcpv_h5, &va01234567, &va_multiplier);
    __m256i vacc01234567;
    qcpo__mm256_add_epi32(&vacc01234567, &vbias, &qcpv_h5);
    __m256i qcpv_h6;
    qcpo__mm256_mullo_epi32(&qcpv_h6, &va89ABCDEF, &va_multiplier);
    __m256i vacc89ABCDEF;
    qcpo__mm256_add_epi32(&vacc89ABCDEF, &vbias, &qcpv_h6);
    __m256i qcpv_h7;
    qcpo__mm256_mullo_epi32(&qcpv_h7, &vb01234567, &vb_multiplier);
    {
      __m256i qcpv_t1;
      qcpo__mm256_add_epi32(&qcpv_t1, &vacc01234567, &qcpv_h7);
      qcp_copy___m256i(&vacc01234567, &qcpv_t1);
    }
    __m256i qcpv_h8;
    qcpo__mm256_mullo_epi32(&qcpv_h8, &vb89ABCDEF, &vb_multiplier);
    {
      __m256i qcpv_t2;
      qcpo__mm256_add_epi32(&qcpv_t2, &vacc89ABCDEF, &qcpv_h8);
      qcp_copy___m256i(&vacc89ABCDEF, &qcpv_t2);
    }
    {
      __m256i qcpv_t3;
      qcpo__mm256_sra_epi32(&qcpv_t3, &vacc01234567, &vshift);
      qcp_copy___m256i(&vacc01234567, &qcpv_t3);
    }
    {
      __m256i qcpv_t4;
      qcpo__mm256_sra_epi32(&qcpv_t4, &vacc89ABCDEF, &vshift);
      qcp_copy___m256i(&vacc89ABCDEF, &qcpv_t4);
    }
    __m256i qcpv_h9;
    qcpo__mm256_packs_epi32(&qcpv_h9, &vacc01234567, &vacc89ABCDEF);
    __m256i vout012389AB4567CDEF;
    qcpo__mm256_adds_epi16(&vout012389AB4567CDEF, &qcpv_h9, &voutput_zero_point);
    __m128i qcpv_h10;
    qcpo__mm256_castsi256_si128(&qcpv_h10, &vout012389AB4567CDEF);
    __m128i qcpv_h11;
    qcpo__mm256_extracti128_si256(&qcpv_h11, &vout012389AB4567CDEF, 1);
    __m128i qcpv_h12;
    qcpo__mm_packs_epi16(&qcpv_h12, &qcpv_h10, &qcpv_h11);
    __m128i vout0123456789ABCDEF;
    qcpo__mm_shuffle_epi32(&vout0123456789ABCDEF, &qcpv_h12, (((3) << 6) | ((1) << 4) | ((2) << 2) | (0)));
    {
      __m128i qcpv_t5;
      qcpo__mm_max_epi8(&qcpv_t5, &vout0123456789ABCDEF, &voutput_min);
      qcp_copy___m128i(&vout0123456789ABCDEF, &qcpv_t5);
    }
    {
      __m128i qcpv_t6;
      qcpo__mm_min_epi8(&qcpv_t6, &vout0123456789ABCDEF, &voutput_max);
      qcp_copy___m128i(&vout0123456789ABCDEF, &qcpv_t6);
    }
    qcpo__mm_storeu_si128((__m128i*) output, &vout0123456789ABCDEF);
    output += 16;
  }
  if (!!(batch != 0)) {
    do {
      __m128i qcpv_h13;
      qcpo__mm_loadl_epi64(&qcpv_h13, (const __m128i*) input_a);
      __m256i va01234567;
      qcpo__mm256_cvtepi8_epi32(&va01234567, &qcpv_h13);
      __m128i qcpv_h14;
      qcpo__mm_loadl_epi64(&qcpv_h14, (const __m128i*) input_b);
      __m256i vb01234567;
      qcpo__mm256_cvtepi8_epi32(&vb01234567, &qcpv_h14);
      input_a += 8;
      input_b += 8;
      __m256i qcpv_h15;
      qcpo__mm256_mullo_epi32(&qcpv_h15, &va01234567, &va_multiplier);
      __m256i vacc01234567;
      qcpo__mm256_add_epi32(&vacc01234567, &vbias, &qcpv_h15);
      __m256i qcpv_h16;
      qcpo__mm256_mullo_epi32(&qcpv_h16, &vb01234567, &vb_multiplier);
      {
        __m256i qcpv_t7;
        qcpo__mm256_add_epi32(&qcpv_t7, &vacc01234567, &qcpv_h16);
        qcp_copy___m256i(&vacc01234567, &qcpv_t7);
      }
      {
        __m256i qcpv_t8;
        qcpo__mm256_sra_epi32(&qcpv_t8, &vacc01234567, &vshift);
        qcp_copy___m256i(&vacc01234567, &qcpv_t8);
      }
      __m128i qcpv_h17;
      qcpo__mm256_castsi256_si128(&qcpv_h17, &vacc01234567);
      __m128i qcpv_h18;
      qcpo__mm256_extracti128_si256(&qcpv_h18, &vacc01234567, 1);
      __m128i qcpv_h19;
      qcpo__mm_packs_epi32(&qcpv_h19, &qcpv_h17, &qcpv_h18);
      __m128i qcpv_h20;
      qcpo__mm256_castsi256_si128(&qcpv_h20, &voutput_zero_point);
      __m128i vout01234567;
      qcpo__mm_adds_epi16(&vout01234567, &qcpv_h19, &qcpv_h20);
      __m128i qcpv_dup1;
      qcp_copy___m128i(&qcpv_dup1, &vout01234567);
      __m128i vout0123456701234567;
      qcpo__mm_packs_epi16(&vout0123456701234567, &vout01234567, &qcpv_dup1);
      {
        __m128i qcpv_t9;
        qcpo__mm_max_epi8(&qcpv_t9, &vout0123456701234567, &voutput_min);
        qcp_copy___m128i(&vout0123456701234567, &qcpv_t9);
      }
      {
        __m128i qcpv_t10;
        qcpo__mm_min_epi8(&qcpv_t10, &vout0123456701234567, &voutput_max);
        qcp_copy___m128i(&vout0123456701234567, &qcpv_t10);
      }
      if (!!(batch >= (8 * sizeof(int8_t)))) {
        qcpo__mm_storel_epi64((__m128i*) output, &vout0123456701234567);
        output += 8;
        batch -= 8 * sizeof(int8_t);
      } else {
        if (batch & (4 * sizeof(int8_t))) {
          qcpo__mm_storeu_si32(output, &vout0123456701234567);
          {
            __m128i qcpv_t11;
            qcpo__mm_srli_epi64(&qcpv_t11, &vout0123456701234567, 32);
            qcp_copy___m128i(&vout0123456701234567, &qcpv_t11);
          }
          output += 4;
        }
        if (batch & (2 * sizeof(int8_t))) {
          qcpo__mm_storeu_si16(output, &vout0123456701234567);
          {
            __m128i qcpv_t12;
            qcpo__mm_srli_epi32(&qcpv_t12, &vout0123456701234567, 16);
            qcp_copy___m128i(&vout0123456701234567, &qcpv_t12);
          }
          output += 2;
        }
        if (batch & (1 * sizeof(int8_t))) {
          *output = (int8_t) qcpo__mm_extract_epi8(&vout0123456701234567, 0);
        }
        batch = 0;
      }
    } while (batch != 0);
  }
}
