// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/qs8-vprelu/avx2.c.in
//   Generator: tools/xngen
//
// Copyright (C) 2024 Intel Corporation
//  
// Redistribution and use in source and binary forms, with or without modification,
// are permitted provided that the following conditions are met:
//  
// 1. Redistributions of source code must retain the above copyright notice,
//    this list of conditions and the following disclaimer.
// 2. Redistributions in binary form must reproduce the above copyright notice,
//    this list of conditions and the following disclaimer in the documentation
//    and/or other materials provided with the distribution.
// 3. Neither the name of the copyright holder nor the names of its contributors
//    may be used to endorse or promote products derived from this software
//    without specific prior written permission.
//  
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
// AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO,
// THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
// ARE DISCLAIMED.  IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS
// BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY,
// OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT
// OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS;
// OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY,
// WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE
// OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE,
// EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
//  
//  
// SPDX-License-Identifier: BSD-3-Clause


#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <emmintrin.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/intrinsics-polyfill.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vbinary.h"

void xnn_qu8_vprelu_ukernel__avx2_u16(
    size_t batch,
    const uint8_t* input_a,
    const uint8_t* input_b,
    uint8_t* output,
    const union xnn_qs8_vprelu_scalar_params* restrict params) XNN_OOB_READS
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input_a != NULL);
  assert(input_b != NULL);
  assert(output != NULL);

  __m256i vinput_zero_point;
  qcpo__mm256_set1_epi32(&vinput_zero_point, params->scalar.input_zero_point);
  __m256i vslope_zero_point;
  qcpo__mm256_set1_epi32(&vslope_zero_point, params->scalar.slope_zero_point);
  __m256 vpositive_multiplier;
  qcpo__mm256_set1_ps(&vpositive_multiplier, params->scalar.positive_multiplier);
  __m256 vnegative_multiplier;
  qcpo__mm256_set1_ps(&vnegative_multiplier, params->scalar.negative_multiplier);
  __m256 voutput_min_less_zero_point;
  qcpo__mm256_set1_ps(&voutput_min_less_zero_point, (int32_t) params->scalar.output_min - (int32_t) params->scalar.output_zero_point);
  __m256 voutput_max_less_zero_point;
  qcpo__mm256_set1_ps(&voutput_max_less_zero_point, (int32_t) params->scalar.output_max - (int32_t) params->scalar.output_zero_point);
  __m256 vmagic_bias;
  qcpo__mm256_set1_ps(&vmagic_bias, 12582912.0f);
  __m256i vmagic_bias_less_output_zero_point;
  qcpo__mm256_set1_epi32(&vmagic_bias_less_output_zero_point, INT32_C(0x4B400000) - (int32_t)params->scalar.output_zero_point);

  for (; batch >= 16 * sizeof(uint8_t); batch -= 16 * sizeof(uint8_t)) {
    __m128i qcpv_h1;
    qcpo__mm_loadu_si64(&qcpv_h1, (const __m128i*) input_a);
    __m256i va0;
    qcpo__mm256_cvtepu8_epi32(&va0, &qcpv_h1);
    __m128i qcpv_h2;
    qcpo__mm_loadu_si64(&qcpv_h2, (const __m128i*) input_b);
    __m256i vb0;
    qcpo__mm256_cvtepu8_epi32(&vb0, &qcpv_h2);
    
    __m128i qcpv_h3;
    qcpo__mm_loadu_si64(&qcpv_h3, (const __m128i*) (input_a + 8));
    __m256i va1;
    qcpo__mm256_cvtepu8_epi32(&va1, &qcpv_h3);
    __m128i qcpv_h4;
    qcpo__mm_loadu_si64(&qcpv_h4, (const __m128i*) (input_b + 8));
    __m256i vb1;
    qcpo__mm256_cvtepu8_epi32(&vb1, &qcpv_h4); 
    input_a += 16;
    input_b += 16;

    __m256i va0_sub;
    qcpo__mm256_sub_epi32(&va0_sub, &va0, &vinput_zero_point);
    __m256i vb0_sub;
    qcpo__mm256_sub_epi32(&vb0_sub, &vb0, &vslope_zero_point);
    __m256i qcpv_h5;
    qcpo__mm256_setzero_si256(&qcpv_h5);
    __m256i vcompare0;
    qcpo__mm256_cmpgt_epi32(&vcompare0, &qcpv_h5, &va0_sub);
    __m256i qcpv_h6;
    qcpo__mm256_mullo_epi32(&qcpv_h6, &va0_sub, &vb0_sub);
    __m256i vacc0;
    qcpo__mm256_blendv_epi8(&vacc0, &va0_sub, &qcpv_h6, &vcompare0);
    __m256i va1_sub;
    qcpo__mm256_sub_epi32(&va1_sub, &va1, &vinput_zero_point);
    __m256i vb1_sub;
    qcpo__mm256_sub_epi32(&vb1_sub, &vb1, &vslope_zero_point);
    __m256i qcpv_h7;
    qcpo__mm256_setzero_si256(&qcpv_h7);
    __m256i vcompare1;
    qcpo__mm256_cmpgt_epi32(&vcompare1, &qcpv_h7, &va1_sub);
    __m256i qcpv_h8;
    qcpo__mm256_mullo_epi32(&qcpv_h8, &va1_sub, &vb1_sub);
    __m256i vacc1;
    qcpo__mm256_blendv_epi8(&vacc1, &va1_sub, &qcpv_h8, &vcompare1);

    __m256 qcpv_h9;
    qcpo__mm256_castsi256_ps(&qcpv_h9, &vcompare0);
    __m256 vscale0;
    qcpo__mm256_blendv_ps(&vscale0, &vpositive_multiplier, &vnegative_multiplier, &qcpv_h9);
    __m256 qcpv_h10;
    qcpo__mm256_cvtepi32_ps(&qcpv_h10, &vacc0);
    __m256 vfpacc0;
    qcpo__mm256_mul_ps(&vfpacc0, &qcpv_h10, &vscale0);
    __m256 qcpv_h11;
    qcpo__mm256_castsi256_ps(&qcpv_h11, &vcompare1);
    __m256 vscale1;
    qcpo__mm256_blendv_ps(&vscale1, &vpositive_multiplier, &vnegative_multiplier, &qcpv_h11);
    __m256 qcpv_h12;
    qcpo__mm256_cvtepi32_ps(&qcpv_h12, &vacc1);
    __m256 vfpacc1;
    qcpo__mm256_mul_ps(&vfpacc1, &qcpv_h12, &vscale1);

    __m256 qcpv_h13;
    qcpo__mm256_max_ps(&qcpv_h13, &vfpacc0, &voutput_min_less_zero_point);
    __m256 vfpacc_clamped0;
    qcpo__mm256_min_ps(&vfpacc_clamped0, &qcpv_h13, &voutput_max_less_zero_point);
    __m256 vfpacc_biased0;
    qcpo__mm256_add_ps(&vfpacc_biased0, &vfpacc_clamped0, &vmagic_bias);
    __m256i qcpv_h14;
    qcpo__mm256_castps_si256(&qcpv_h14, &vfpacc_biased0);
    __m256i vout0;
    qcpo__mm256_sub_epi32(&vout0, &qcpv_h14, &vmagic_bias_less_output_zero_point);
    __m256 qcpv_h15;
    qcpo__mm256_max_ps(&qcpv_h15, &vfpacc1, &voutput_min_less_zero_point);
    __m256 vfpacc_clamped1;
    qcpo__mm256_min_ps(&vfpacc_clamped1, &qcpv_h15, &voutput_max_less_zero_point);
    __m256 vfpacc_biased1;
    qcpo__mm256_add_ps(&vfpacc_biased1, &vfpacc_clamped1, &vmagic_bias);
    __m256i qcpv_h16;
    qcpo__mm256_castps_si256(&qcpv_h16, &vfpacc_biased1);
    __m256i vout1;
    qcpo__mm256_sub_epi32(&vout1, &qcpv_h16, &vmagic_bias_less_output_zero_point);

    __m128i vout_low0;
    qcpo__mm256_castsi256_si128(&vout_low0, &vout0);
    __m128i vout_high0;
    qcpo__mm256_extracti128_si256(&vout_high0, &vout0, 1);
    __m128i vout_packed160;
    qcpo__mm_packs_epi32(&vout_packed160, &vout_low0, &vout_high0);
    __m128i qcpv_dup1;
    qcp_copy___m128i(&qcpv_dup1, &vout_packed160);
    __m128i vout_final0;
    qcpo__mm_packus_epi16(&vout_final0, &vout_packed160, &qcpv_dup1);
    __m128i vout_low1;
    qcpo__mm256_castsi256_si128(&vout_low1, &vout1);
    __m128i vout_high1;
    qcpo__mm256_extracti128_si256(&vout_high1, &vout1, 1);
    __m128i vout_packed161;
    qcpo__mm_packs_epi32(&vout_packed161, &vout_low1, &vout_high1);
    __m128i qcpv_dup2;
    qcp_copy___m128i(&qcpv_dup2, &vout_packed161);
    __m128i vout_final1;
    qcpo__mm_packus_epi16(&vout_final1, &vout_packed161, &qcpv_dup2);

    qcpo__mm_storeu_si64((__m128i*)(output), &vout_final0);

    qcpo__mm_storeu_si64((__m128i*)(output + 8), &vout_final1);

    output += 16;
  }

  for (; batch >= 8 * sizeof(uint8_t); batch -= 8 * sizeof(uint8_t)) {
    __m128i qcpv_h17;
    qcpo__mm_loadu_si64(&qcpv_h17, (const __m128i*) input_a);
    __m256i va;
    qcpo__mm256_cvtepu8_epi32(&va, &qcpv_h17);
    __m128i qcpv_h18;
    qcpo__mm_loadu_si64(&qcpv_h18, (const __m128i*) input_b);
    __m256i vb;
    qcpo__mm256_cvtepu8_epi32(&vb, &qcpv_h18);
    __m256i va_sub;
    qcpo__mm256_sub_epi32(&va_sub, &va, &vinput_zero_point);
    __m256i vb_sub;
    qcpo__mm256_sub_epi32(&vb_sub, &vb, &vslope_zero_point);
    __m256i qcpv_h19;
    qcpo__mm256_setzero_si256(&qcpv_h19);
    __m256i vcompare;
    qcpo__mm256_cmpgt_epi32(&vcompare, &qcpv_h19, &va_sub);
    __m256i qcpv_h20;
    qcpo__mm256_mullo_epi32(&qcpv_h20, &va_sub, &vb_sub);
    __m256i vacc;
    qcpo__mm256_blendv_epi8(&vacc, &va_sub, &qcpv_h20, &vcompare);
    __m256 qcpv_h21;
    qcpo__mm256_castsi256_ps(&qcpv_h21, &vcompare);
    __m256 vscale;
    qcpo__mm256_blendv_ps(&vscale, &vpositive_multiplier, &vnegative_multiplier, &qcpv_h21);
    __m256 qcpv_h22;
    qcpo__mm256_cvtepi32_ps(&qcpv_h22, &vacc);
    __m256 vfpacc;
    qcpo__mm256_mul_ps(&vfpacc, &qcpv_h22, &vscale);
    __m256 qcpv_h23;
    qcpo__mm256_max_ps(&qcpv_h23, &vfpacc, &voutput_min_less_zero_point);
    __m256 vfpacc_clamped;
    qcpo__mm256_min_ps(&vfpacc_clamped, &qcpv_h23, &voutput_max_less_zero_point);
    __m256 vfpacc_biased;
    qcpo__mm256_add_ps(&vfpacc_biased, &vfpacc_clamped, &vmagic_bias);
    __m256i qcpv_h24;
    qcpo__mm256_castps_si256(&qcpv_h24, &vfpacc_biased);
    __m256i vout;
    qcpo__mm256_sub_epi32(&vout, &qcpv_h24, &vmagic_bias_less_output_zero_point);
    input_a+=8;
    input_b+=8;
    __m128i vout_low;
    qcpo__mm256_castsi256_si128(&vout_low, &vout);
    __m128i vout_high;
    qcpo__mm256_extracti128_si256(&vout_high, &vout, 1);
    __m128i vout_packed16;
    qcpo__mm_packs_epi32(&vout_packed16, &vout_low, &vout_high);
    __m128i qcpv_dup3;
    qcp_copy___m128i(&qcpv_dup3, &vout_packed16);
    __m128i vout_final;
    qcpo__mm_packus_epi16(&vout_final, &vout_packed16, &qcpv_dup3);
    qcpo__mm_storeu_si64((__m128i*) output, &vout_final);
    output+=8;
  }

  if XNN_UNLIKELY(batch != 0) {
    assert(batch >= 1 * sizeof(uint8_t));
    assert(batch <= 7 * sizeof(uint8_t));

    __m128i qcpv_h25;
    qcpo__mm_loadu_si128(&qcpv_h25, (const __m128i*) input_a);
    __m256i va;
    qcpo__mm256_cvtepu8_epi32(&va, &qcpv_h25);
    __m128i qcpv_h26;
    qcpo__mm_loadu_si128(&qcpv_h26, (const __m128i*) input_b);
    __m256i vb;
    qcpo__mm256_cvtepu8_epi32(&vb, &qcpv_h26);
    __m256i va_sub;
    qcpo__mm256_sub_epi32(&va_sub, &va, &vinput_zero_point);
    __m256i vb_sub;
    qcpo__mm256_sub_epi32(&vb_sub, &vb, &vslope_zero_point);
    __m256i qcpv_h27;
    qcpo__mm256_setzero_si256(&qcpv_h27);
    __m256i vcompare;
    qcpo__mm256_cmpgt_epi32(&vcompare, &qcpv_h27, &va_sub);
    __m256i qcpv_h28;
    qcpo__mm256_mullo_epi32(&qcpv_h28, &va_sub, &vb_sub);
    __m256i vacc;
    qcpo__mm256_blendv_epi8(&vacc, &va_sub, &qcpv_h28, &vcompare);
    __m256 qcpv_h29;
    qcpo__mm256_castsi256_ps(&qcpv_h29, &vcompare);
    __m256 vscale;
    qcpo__mm256_blendv_ps(&vscale, &vpositive_multiplier, &vnegative_multiplier, &qcpv_h29);
    __m256 qcpv_h30;
    qcpo__mm256_cvtepi32_ps(&qcpv_h30, &vacc);
    __m256 vfpacc;
    qcpo__mm256_mul_ps(&vfpacc, &qcpv_h30, &vscale);
    __m256 qcpv_h31;
    qcpo__mm256_max_ps(&qcpv_h31, &vfpacc, &voutput_min_less_zero_point);
    __m256 vfpacc_clamped;
    qcpo__mm256_min_ps(&vfpacc_clamped, &qcpv_h31, &voutput_max_less_zero_point);
    __m256 vfpacc_biased;
    qcpo__mm256_add_ps(&vfpacc_biased, &vfpacc_clamped, &vmagic_bias);
    __m256i qcpv_h32;
    qcpo__mm256_castps_si256(&qcpv_h32, &vfpacc_biased);
    __m256i vout;
    qcpo__mm256_sub_epi32(&vout, &qcpv_h32, &vmagic_bias_less_output_zero_point);
    __m128i vout_low;
    qcpo__mm256_castsi256_si128(&vout_low, &vout);
    __m128i vout_high;
    qcpo__mm256_extracti128_si256(&vout_high, &vout, 1);
    __m128i vout_packed16;
    qcpo__mm_packs_epi32(&vout_packed16, &vout_low, &vout_high);
    __m128i qcpv_dup4;
    qcp_copy___m128i(&qcpv_dup4, &vout_packed16);
    __m128i vout_final;
    qcpo__mm_packus_epi16(&vout_final, &vout_packed16, &qcpv_dup4);
   
    if (batch & (4 * sizeof(uint8_t))) {
      qcpo__mm_storeu_si32(output, &vout_final);
      {
        __m128i qcpv_t1;
        qcpo__mm_srli_epi64(&qcpv_t1, &vout_final, 32);
        qcp_copy___m128i(&vout_final, &qcpv_t1);
      }
      output += 4;
    }

    if (batch & (2 * sizeof(uint8_t))) {
     qcpo__mm_storeu_si16(output, &vout_final);
      {
        __m128i qcpv_t2;
        qcpo__mm_srli_epi32(&qcpv_t2, &vout_final, 16);
        qcp_copy___m128i(&vout_final, &qcpv_t2);
      }
      output += 2;
    }
    if (batch & (1 * sizeof(uint8_t))) {
      *output = (uint8_t) qcpo__mm_extract_epi8(&vout_final, 0);
    }
  }
}
