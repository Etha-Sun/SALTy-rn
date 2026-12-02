// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-vsigmoid/avx-rr2-p5.c.in
//   Generator: tools/xngen
//
// Copyright 2020 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <immintrin.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vunary.h"


void xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  const int32_t mask_table[14] = {-1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0};

  __m256 vsign_mask;
  qcpo__mm256_set1_ps(&vsign_mask, -0.0f);
  __m256 vmagic_bias;
  qcpo__mm256_set1_ps(&vmagic_bias, 12583039.0f);
  __m256 vlog2e;
  qcpo__mm256_set1_ps(&vlog2e, 1.44269502162933349609375f);
  __m256 vminus_ln2_hi;
  qcpo__mm256_set1_ps(&vminus_ln2_hi, -0.693145751953125f);
  __m256 vminus_ln2_lo;
  qcpo__mm256_set1_ps(&vminus_ln2_lo, -1.428606765330187045037746429443359375e-6f);
  __m256 vc5;
  qcpo__mm256_set1_ps(&vc5, 0.00828929059207439422607421875f);
  __m256 vc4;
  qcpo__mm256_set1_ps(&vc4, 0.0418978221714496612548828125f);
  __m256 vc3;
  qcpo__mm256_set1_ps(&vc3, 0.16667652130126953125f);
  __m256 vc2;
  qcpo__mm256_set1_ps(&vc2, 0.4999915063381195068359375f);
  __m256 vc1;
  qcpo__mm256_set1_ps(&vc1, 0.999999701976776123046875f);
  __m256 vone;
  qcpo__mm256_set1_ps(&vone, 1.0f);
  __m256 vdenorm_cutoff;
  qcpo__mm256_set1_ps(&vdenorm_cutoff, -87.33654022216796875f);

  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;
  /* R27: empty asm removed (macro XNN_FORCE_REALIZATION) */;;


  for (; batch >= 16 * sizeof(float); batch -= 16 * sizeof(float)) {
    __m256 vx0;
    qcpo__mm256_loadu_ps(&vx0, input);
    __m256 vx1;
    qcpo__mm256_loadu_ps(&vx1, input + 8);
    input += 16;

    __m256 vz0;
    qcpo__mm256_or_ps(&vz0, &vx0, &vsign_mask);
    __m256 vz1;
    qcpo__mm256_or_ps(&vz1, &vx1, &vsign_mask);

    __m256 qcpv_h1;
    qcpo__mm256_mul_ps(&qcpv_h1, &vz0, &vlog2e);
    __m256 vn0;
    qcpo__mm256_add_ps(&vn0, &qcpv_h1, &vmagic_bias);
    __m256 qcpv_h2;
    qcpo__mm256_mul_ps(&qcpv_h2, &vz1, &vlog2e);
    __m256 vn1;
    qcpo__mm256_add_ps(&vn1, &qcpv_h2, &vmagic_bias);

    __m128 qcpv_h3;
    qcpo__mm256_castps256_ps128(&qcpv_h3, &vn0);
    __m128i qcpv_h4;
    qcpo__mm_castps_si128(&qcpv_h4, &qcpv_h3);
    __m128i qcpv_h5;
    qcpo__mm_slli_epi32(&qcpv_h5, &qcpv_h4, 23);
    __m128 vs_lo0;
    qcpo__mm_castsi128_ps(&vs_lo0, &qcpv_h5);
    __m128 qcpv_h6;
    qcpo__mm256_extractf128_ps(&qcpv_h6, &vn0, 1);
    __m128i qcpv_h7;
    qcpo__mm_castps_si128(&qcpv_h7, &qcpv_h6);
    __m128i qcpv_h8;
    qcpo__mm_slli_epi32(&qcpv_h8, &qcpv_h7, 23);
    __m128 vs_hi0;
    qcpo__mm_castsi128_ps(&vs_hi0, &qcpv_h8);
    __m256 qcpv_h9;
    qcpo__mm256_castps128_ps256(&qcpv_h9, &vs_lo0);
    __m256 vs0;
    qcpo__mm256_insertf128_ps(&vs0, &qcpv_h9, &vs_hi0, 1);
    __m128 qcpv_h10;
    qcpo__mm256_castps256_ps128(&qcpv_h10, &vn1);
    __m128i qcpv_h11;
    qcpo__mm_castps_si128(&qcpv_h11, &qcpv_h10);
    __m128i qcpv_h12;
    qcpo__mm_slli_epi32(&qcpv_h12, &qcpv_h11, 23);
    __m128 vs_lo1;
    qcpo__mm_castsi128_ps(&vs_lo1, &qcpv_h12);
    __m128 qcpv_h13;
    qcpo__mm256_extractf128_ps(&qcpv_h13, &vn1, 1);
    __m128i qcpv_h14;
    qcpo__mm_castps_si128(&qcpv_h14, &qcpv_h13);
    __m128i qcpv_h15;
    qcpo__mm_slli_epi32(&qcpv_h15, &qcpv_h14, 23);
    __m128 vs_hi1;
    qcpo__mm_castsi128_ps(&vs_hi1, &qcpv_h15);
    __m256 qcpv_h16;
    qcpo__mm256_castps128_ps256(&qcpv_h16, &vs_lo1);
    __m256 vs1;
    qcpo__mm256_insertf128_ps(&vs1, &qcpv_h16, &vs_hi1, 1);

    {
      __m256 qcpv_t1;
      qcpo__mm256_sub_ps(&qcpv_t1, &vn0, &vmagic_bias);
      qcp_copy___m256(&vn0, &qcpv_t1);
    }
    {
      __m256 qcpv_t2;
      qcpo__mm256_sub_ps(&qcpv_t2, &vn1, &vmagic_bias);
      qcp_copy___m256(&vn1, &qcpv_t2);
    }

    __m256 qcpv_h17;
    qcpo__mm256_mul_ps(&qcpv_h17, &vn0, &vminus_ln2_hi);
    __m256 vt0;
    qcpo__mm256_add_ps(&vt0, &qcpv_h17, &vz0);
    __m256 qcpv_h18;
    qcpo__mm256_mul_ps(&qcpv_h18, &vn1, &vminus_ln2_hi);
    __m256 vt1;
    qcpo__mm256_add_ps(&vt1, &qcpv_h18, &vz1);

    __m256 qcpv_h19;
    qcpo__mm256_mul_ps(&qcpv_h19, &vn0, &vminus_ln2_lo);
    {
      __m256 qcpv_t3;
      qcpo__mm256_add_ps(&qcpv_t3, &qcpv_h19, &vt0);
      qcp_copy___m256(&vt0, &qcpv_t3);
    }
    __m256 qcpv_h20;
    qcpo__mm256_mul_ps(&qcpv_h20, &vn1, &vminus_ln2_lo);
    {
      __m256 qcpv_t4;
      qcpo__mm256_add_ps(&qcpv_t4, &qcpv_h20, &vt1);
      qcp_copy___m256(&vt1, &qcpv_t4);
    }

    __m256 qcpv_h21;
    qcpo__mm256_mul_ps(&qcpv_h21, &vc5, &vt0);
    __m256 vp0;
    qcpo__mm256_add_ps(&vp0, &qcpv_h21, &vc4);
    __m256 qcpv_h22;
    qcpo__mm256_mul_ps(&qcpv_h22, &vc5, &vt1);
    __m256 vp1;
    qcpo__mm256_add_ps(&vp1, &qcpv_h22, &vc4);

    __m256 qcpv_h23;
    qcpo__mm256_mul_ps(&qcpv_h23, &vp0, &vt0);
    qcpo__mm256_add_ps(&vp0, &qcpv_h23, &vc3);
    __m256 qcpv_h24;
    qcpo__mm256_mul_ps(&qcpv_h24, &vp1, &vt1);
    qcpo__mm256_add_ps(&vp1, &qcpv_h24, &vc3);

    __m256 qcpv_h25;
    qcpo__mm256_mul_ps(&qcpv_h25, &vp0, &vt0);
    qcpo__mm256_add_ps(&vp0, &qcpv_h25, &vc2);
    __m256 qcpv_h26;
    qcpo__mm256_mul_ps(&qcpv_h26, &vp1, &vt1);
    qcpo__mm256_add_ps(&vp1, &qcpv_h26, &vc2);

    __m256 qcpv_h27;
    qcpo__mm256_mul_ps(&qcpv_h27, &vp0, &vt0);
    qcpo__mm256_add_ps(&vp0, &qcpv_h27, &vc1);
    __m256 qcpv_h28;
    qcpo__mm256_mul_ps(&qcpv_h28, &vp1, &vt1);
    qcpo__mm256_add_ps(&vp1, &qcpv_h28, &vc1);

    {
      __m256 qcpv_t5;
      qcpo__mm256_mul_ps(&qcpv_t5, &vt0, &vs0);
      qcp_copy___m256(&vt0, &qcpv_t5);
    }
    {
      __m256 qcpv_t6;
      qcpo__mm256_mul_ps(&qcpv_t6, &vt1, &vs1);
      qcp_copy___m256(&vt1, &qcpv_t6);
    }

    __m256 qcpv_h29;
    qcpo__mm256_mul_ps(&qcpv_h29, &vt0, &vp0);
    __m256 ve0;
    qcpo__mm256_add_ps(&ve0, &qcpv_h29, &vs0);
    __m256 qcpv_h30;
    qcpo__mm256_mul_ps(&qcpv_h30, &vt1, &vp1);
    __m256 ve1;
    qcpo__mm256_add_ps(&ve1, &qcpv_h30, &vs1);

    __m256 vd0;
    qcpo__mm256_add_ps(&vd0, &ve0, &vone);
    __m256 vd1;
    qcpo__mm256_add_ps(&vd1, &ve1, &vone);

    __m256 vf0;
    qcpo__mm256_div_ps(&vf0, &ve0, &vd0);
    __m256 vf1;
    qcpo__mm256_div_ps(&vf1, &ve1, &vd1);

    __m256 qcpv_h31;
    qcpo__mm256_cmp_ps(&qcpv_h31, &vz0, &vdenorm_cutoff, _CMP_LT_OS);
    {
      __m256 qcpv_t7;
      qcpo__mm256_andnot_ps(&qcpv_t7, &qcpv_h31, &vf0);
      qcp_copy___m256(&vf0, &qcpv_t7);
    }
    __m256 qcpv_h32;
    qcpo__mm256_cmp_ps(&qcpv_h32, &vz1, &vdenorm_cutoff, _CMP_LT_OS);
    {
      __m256 qcpv_t8;
      qcpo__mm256_andnot_ps(&qcpv_t8, &qcpv_h32, &vf1);
      qcp_copy___m256(&vf1, &qcpv_t8);
    }

    __m256 qcpv_h33;
    qcpo__mm256_sub_ps(&qcpv_h33, &vone, &vf0);
    {
      __m256 qcpv_t9;
      qcpo__mm256_blendv_ps(&qcpv_t9, &qcpv_h33, &vf0, &vx0);
      qcp_copy___m256(&vf0, &qcpv_t9);
    }
    __m256 qcpv_h34;
    qcpo__mm256_sub_ps(&qcpv_h34, &vone, &vf1);
    {
      __m256 qcpv_t10;
      qcpo__mm256_blendv_ps(&qcpv_t10, &qcpv_h34, &vf1, &vx1);
      qcp_copy___m256(&vf1, &qcpv_t10);
    }

    qcpo__mm256_storeu_ps(output, &vf0);
    qcpo__mm256_storeu_ps(output + 8, &vf1);
    output += 16;
  }
  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {
    __m256 vx;
    qcpo__mm256_loadu_ps(&vx, input);
    input += 8;

    __m256 vz;
    qcpo__mm256_or_ps(&vz, &vx, &vsign_mask);

    __m256 qcpv_h35;
    qcpo__mm256_mul_ps(&qcpv_h35, &vz, &vlog2e);
    __m256 vn;
    qcpo__mm256_add_ps(&vn, &qcpv_h35, &vmagic_bias);

    __m128 qcpv_h36;
    qcpo__mm256_castps256_ps128(&qcpv_h36, &vn);
    __m128i qcpv_h37;
    qcpo__mm_castps_si128(&qcpv_h37, &qcpv_h36);
    __m128i qcpv_h38;
    qcpo__mm_slli_epi32(&qcpv_h38, &qcpv_h37, 23);
    __m128 vs_lo;
    qcpo__mm_castsi128_ps(&vs_lo, &qcpv_h38);
    __m128 qcpv_h39;
    qcpo__mm256_extractf128_ps(&qcpv_h39, &vn, 1);
    __m128i qcpv_h40;
    qcpo__mm_castps_si128(&qcpv_h40, &qcpv_h39);
    __m128i qcpv_h41;
    qcpo__mm_slli_epi32(&qcpv_h41, &qcpv_h40, 23);
    __m128 vs_hi;
    qcpo__mm_castsi128_ps(&vs_hi, &qcpv_h41);
    __m256 qcpv_h42;
    qcpo__mm256_castps128_ps256(&qcpv_h42, &vs_lo);
    __m256 vs;
    qcpo__mm256_insertf128_ps(&vs, &qcpv_h42, &vs_hi, 1);

    {
      __m256 qcpv_t11;
      qcpo__mm256_sub_ps(&qcpv_t11, &vn, &vmagic_bias);
      qcp_copy___m256(&vn, &qcpv_t11);
    }

    __m256 qcpv_h43;
    qcpo__mm256_mul_ps(&qcpv_h43, &vn, &vminus_ln2_hi);
    __m256 vt;
    qcpo__mm256_add_ps(&vt, &qcpv_h43, &vz);
    __m256 qcpv_h44;
    qcpo__mm256_mul_ps(&qcpv_h44, &vn, &vminus_ln2_lo);
    {
      __m256 qcpv_t12;
      qcpo__mm256_add_ps(&qcpv_t12, &qcpv_h44, &vt);
      qcp_copy___m256(&vt, &qcpv_t12);
    }

    __m256 qcpv_h45;
    qcpo__mm256_mul_ps(&qcpv_h45, &vc5, &vt);
    __m256 vp;
    qcpo__mm256_add_ps(&vp, &qcpv_h45, &vc4);
    __m256 qcpv_h46;
    qcpo__mm256_mul_ps(&qcpv_h46, &vp, &vt);
    qcpo__mm256_add_ps(&vp, &qcpv_h46, &vc3);
    __m256 qcpv_h47;
    qcpo__mm256_mul_ps(&qcpv_h47, &vp, &vt);
    qcpo__mm256_add_ps(&vp, &qcpv_h47, &vc2);
    __m256 qcpv_h48;
    qcpo__mm256_mul_ps(&qcpv_h48, &vp, &vt);
    qcpo__mm256_add_ps(&vp, &qcpv_h48, &vc1);

    {
      __m256 qcpv_t13;
      qcpo__mm256_mul_ps(&qcpv_t13, &vt, &vs);
      qcp_copy___m256(&vt, &qcpv_t13);
    }
    __m256 qcpv_h49;
    qcpo__mm256_mul_ps(&qcpv_h49, &vt, &vp);
    __m256 ve;
    qcpo__mm256_add_ps(&ve, &qcpv_h49, &vs);

    __m256 vd;
    qcpo__mm256_add_ps(&vd, &ve, &vone);
    __m256 vf;
    qcpo__mm256_div_ps(&vf, &ve, &vd);

    __m256 qcpv_h50;
    qcpo__mm256_cmp_ps(&qcpv_h50, &vz, &vdenorm_cutoff, _CMP_LT_OS);
    {
      __m256 qcpv_t14;
      qcpo__mm256_andnot_ps(&qcpv_t14, &qcpv_h50, &vf);
      qcp_copy___m256(&vf, &qcpv_t14);
    }
    __m256 qcpv_h51;
    qcpo__mm256_sub_ps(&qcpv_h51, &vone, &vf);
    {
      __m256 qcpv_t15;
      qcpo__mm256_blendv_ps(&qcpv_t15, &qcpv_h51, &vf, &vx);
      qcp_copy___m256(&vf, &qcpv_t15);
    }

    qcpo__mm256_storeu_ps(output, &vf);
    output += 8;
  }
  if XNN_UNLIKELY(batch != 0) {
    assert(batch >= 1 * sizeof(float));
    assert(batch <= 7 * sizeof(float));
    __m256i vmask;
    qcpo__mm256_loadu_si256(&vmask, (const __m256i*) ((uintptr_t) &mask_table[7] - batch));

    __m256 vx;
    qcpo__mm256_maskload_ps(&vx, input, &vmask);

    __m256 vz;
    qcpo__mm256_or_ps(&vz, &vx, &vsign_mask);

    __m256 qcpv_h52;
    qcpo__mm256_mul_ps(&qcpv_h52, &vz, &vlog2e);
    __m256 vn;
    qcpo__mm256_add_ps(&vn, &qcpv_h52, &vmagic_bias);
    __m128 qcpv_h53;
    qcpo__mm256_castps256_ps128(&qcpv_h53, &vn);
    __m128i qcpv_h54;
    qcpo__mm_castps_si128(&qcpv_h54, &qcpv_h53);
    __m128i qcpv_h55;
    qcpo__mm_slli_epi32(&qcpv_h55, &qcpv_h54, 23);
    __m128 vs_lo;
    qcpo__mm_castsi128_ps(&vs_lo, &qcpv_h55);
    __m128 qcpv_h56;
    qcpo__mm256_extractf128_ps(&qcpv_h56, &vn, 1);
    __m128i qcpv_h57;
    qcpo__mm_castps_si128(&qcpv_h57, &qcpv_h56);
    __m128i qcpv_h58;
    qcpo__mm_slli_epi32(&qcpv_h58, &qcpv_h57, 23);
    __m128 vs_hi;
    qcpo__mm_castsi128_ps(&vs_hi, &qcpv_h58);
    __m256 qcpv_h59;
    qcpo__mm256_castps128_ps256(&qcpv_h59, &vs_lo);
    __m256 vs;
    qcpo__mm256_insertf128_ps(&vs, &qcpv_h59, &vs_hi, 1);

    {
      __m256 qcpv_t16;
      qcpo__mm256_sub_ps(&qcpv_t16, &vn, &vmagic_bias);
      qcp_copy___m256(&vn, &qcpv_t16);
    }

    __m256 qcpv_h60;
    qcpo__mm256_mul_ps(&qcpv_h60, &vn, &vminus_ln2_hi);
    __m256 vt;
    qcpo__mm256_add_ps(&vt, &qcpv_h60, &vz);
    __m256 qcpv_h61;
    qcpo__mm256_mul_ps(&qcpv_h61, &vn, &vminus_ln2_lo);
    {
      __m256 qcpv_t17;
      qcpo__mm256_add_ps(&qcpv_t17, &qcpv_h61, &vt);
      qcp_copy___m256(&vt, &qcpv_t17);
    }

    __m256 qcpv_h62;
    qcpo__mm256_mul_ps(&qcpv_h62, &vc5, &vt);
    __m256 vp;
    qcpo__mm256_add_ps(&vp, &qcpv_h62, &vc4);
    __m256 qcpv_h63;
    qcpo__mm256_mul_ps(&qcpv_h63, &vp, &vt);
    qcpo__mm256_add_ps(&vp, &qcpv_h63, &vc3);
    __m256 qcpv_h64;
    qcpo__mm256_mul_ps(&qcpv_h64, &vp, &vt);
    qcpo__mm256_add_ps(&vp, &qcpv_h64, &vc2);
    __m256 qcpv_h65;
    qcpo__mm256_mul_ps(&qcpv_h65, &vp, &vt);
    qcpo__mm256_add_ps(&vp, &qcpv_h65, &vc1);

    {
      __m256 qcpv_t18;
      qcpo__mm256_mul_ps(&qcpv_t18, &vt, &vs);
      qcp_copy___m256(&vt, &qcpv_t18);
    }
    __m256 qcpv_h66;
    qcpo__mm256_mul_ps(&qcpv_h66, &vt, &vp);
    __m256 ve;
    qcpo__mm256_add_ps(&ve, &qcpv_h66, &vs);

    __m256 vd;
    qcpo__mm256_add_ps(&vd, &ve, &vone);
    __m256 vf;
    qcpo__mm256_div_ps(&vf, &ve, &vd);

    __m256 qcpv_h67;
    qcpo__mm256_cmp_ps(&qcpv_h67, &vz, &vdenorm_cutoff, _CMP_LT_OS);
    {
      __m256 qcpv_t19;
      qcpo__mm256_andnot_ps(&qcpv_t19, &qcpv_h67, &vf);
      qcp_copy___m256(&vf, &qcpv_t19);
    }
    __m256 qcpv_h68;
    qcpo__mm256_sub_ps(&qcpv_h68, &vone, &vf);
    {
      __m256 qcpv_t20;
      qcpo__mm256_blendv_ps(&qcpv_t20, &qcpv_h68, &vf, &vx);
      qcp_copy___m256(&vf, &qcpv_t20);
    }

    __m128 vf_lo;
    qcpo__mm256_castps256_ps128(&vf_lo, &vf);
    if (batch & (4 * sizeof(float))) {
      qcpo__mm_storeu_ps(output, &vf_lo);
      qcpo__mm256_extractf128_ps(&vf_lo, &vf, 1);
      output += 4;
    }
    if (batch & (2 * sizeof(float))) {
      qcpo__mm_storel_pi((__m64*) output, &vf_lo);
      __m128 qcpv_dup1;
      qcp_copy___m128(&qcpv_dup1, &vf_lo);
      {
        __m128 qcpv_t21;
        qcpo__mm_movehl_ps(&qcpv_t21, &vf_lo, &qcpv_dup1);
        qcp_copy___m128(&vf_lo, &qcpv_t21);
      }
      output += 2;
    }
    if (batch & (1 * sizeof(float))) {
      qcpo__mm_store_ss(output, &vf_lo);
    }
  }
}
