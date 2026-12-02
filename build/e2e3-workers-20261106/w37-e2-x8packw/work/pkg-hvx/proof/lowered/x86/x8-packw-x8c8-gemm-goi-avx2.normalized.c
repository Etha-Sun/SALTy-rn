// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/x8-packw/kr-avxvnni.c.in
//   Generator: tools/xngen
//
// Copyright 2024 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.


#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <immintrin.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/packw.h"
#include "src/xnnpack/unaligned.h"


XNN_INLINE static uint64_t safe_load_u64(const void* address, size_t n) {
  uint64_t value = 0;
  assert(n <= sizeof(uint64_t));
  const uint8_t* bytes = (const uint8_t*) address;
  for (size_t i = 0; i < n; ++i) {
    value |= (uint64_t) bytes[i] << (i * 8);
  }
  return value;
}


void xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2(
  size_t g,
  size_t nc,
  size_t kc,
  size_t nr,
  size_t kr,
  size_t sr,
  const int8_t* weights,
  const uint32_t* bias,
  const void* scale,
  int8_t* packed_weights,
  size_t extra_bytes,
  const void* params)
{
  assert(g != 0);
  assert(nc != 0);
  assert(kc != 0);
  assert(nr == 8);
  assert(kr == 8);
  assert(sr == 1);
  assert(weights != NULL);
  assert(packed_weights != NULL);
  assert(params != NULL);

  int8_t* out = (int8_t*) packed_weights;
  const uint32_t* b = (const uint32_t*) bias;


  while (1) {
    // NC main loop multiple of 8
    const int8_t* w0 = (const int8_t*) weights;
    size_t n = nc;
    for (;n >= 8; n -= 8) {
      const int8_t* w1 = w0 + kc;
      const int8_t* w2 = w1 + kc;
      const int8_t* w3 = w2 + kc;
      const int8_t* w4 = w3 + kc;
      const int8_t* w5 = w4 + kc;
      const int8_t* w6 = w5 + kc;
      const int8_t* w7 = w6 + kc;

      if XNN_LIKELY(b != NULL) {
        __m256i vb0;
        qcpo__mm256_loadu_si256(&vb0, (const __m256i*) (b + 0));
        qcpo__mm256_storeu_si256((__m256i*) (out + 0), &vb0);
        b += 8;
      } else {
        __m256i qcpv_h1;
        qcpo__mm256_setzero_si256(&qcpv_h1);
        qcpo__mm256_storeu_si256((__m256i*) (out + 0), &qcpv_h1);
      }
      out += 8 * sizeof(uint32_t);



      size_t k = kc;
      // KC main loop multiple of 8x32
      for (; k >= 32; k -= 32) {
        __m256i v0_0123;
        qcpo__mm256_loadu_si256(&v0_0123, (const __m256i*) w0);
        __m256i v1_0123;
        qcpo__mm256_loadu_si256(&v1_0123, (const __m256i*) w1);
        __m256i v2_0123;
        qcpo__mm256_loadu_si256(&v2_0123, (const __m256i*) w2);
        __m256i v3_0123;
        qcpo__mm256_loadu_si256(&v3_0123, (const __m256i*) w3);
        __m256i v4_0123;
        qcpo__mm256_loadu_si256(&v4_0123, (const __m256i*) w4);
        __m256i v5_0123;
        qcpo__mm256_loadu_si256(&v5_0123, (const __m256i*) w5);
        __m256i v6_0123;
        qcpo__mm256_loadu_si256(&v6_0123, (const __m256i*) w6);
        __m256i v7_0123;
        qcpo__mm256_loadu_si256(&v7_0123, (const __m256i*) w7);

        __m256i v01_02;
        qcpo__mm256_unpacklo_epi64(&v01_02, &v0_0123, &v1_0123);
        __m256i v01_13;
        qcpo__mm256_unpackhi_epi64(&v01_13, &v0_0123, &v1_0123);
        __m256i v23_02;
        qcpo__mm256_unpacklo_epi64(&v23_02, &v2_0123, &v3_0123);
        __m256i v23_13;
        qcpo__mm256_unpackhi_epi64(&v23_13, &v2_0123, &v3_0123);
        __m256i v45_02;
        qcpo__mm256_unpacklo_epi64(&v45_02, &v4_0123, &v5_0123);
        __m256i v45_13;
        qcpo__mm256_unpackhi_epi64(&v45_13, &v4_0123, &v5_0123);
        __m256i v67_02;
        qcpo__mm256_unpacklo_epi64(&v67_02, &v6_0123, &v7_0123);
        __m256i v67_13;
        qcpo__mm256_unpackhi_epi64(&v67_13, &v6_0123, &v7_0123);


        __m256i v0_0;
        qcpo__mm256_permute2f128_si256(&v0_0, &v01_02, &v23_02, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v0_1;
        qcpo__mm256_permute2f128_si256(&v0_1, &v01_13, &v23_13, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v0_2;
        qcpo__mm256_permute2f128_si256(&v0_2, &v01_02, &v23_02, _MM_SHUFFLE(0, 3, 0, 1));
        __m256i v0_3;
        qcpo__mm256_permute2f128_si256(&v0_3, &v01_13, &v23_13, _MM_SHUFFLE(0, 3, 0, 1));
        __m256i v4_0;
        qcpo__mm256_permute2f128_si256(&v4_0, &v45_02, &v67_02, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v4_1;
        qcpo__mm256_permute2f128_si256(&v4_1, &v45_13, &v67_13, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v4_2;
        qcpo__mm256_permute2f128_si256(&v4_2, &v45_02, &v67_02, _MM_SHUFFLE(0, 3, 0, 1));
        __m256i v4_3;
        qcpo__mm256_permute2f128_si256(&v4_3, &v45_13, &v67_13, _MM_SHUFFLE(0, 3, 0, 1));


        qcpo__mm256_storeu_si256((__m256i *)&out[0],  &v0_0);
        qcpo__mm256_storeu_si256((__m256i *)&out[32],  &v4_0);
        qcpo__mm256_storeu_si256((__m256i *)&out[64],  &v0_1);
        qcpo__mm256_storeu_si256((__m256i *)&out[96],  &v4_1);
        qcpo__mm256_storeu_si256((__m256i *)&out[128],  &v0_2);
        qcpo__mm256_storeu_si256((__m256i *)&out[160],  &v4_2);
        qcpo__mm256_storeu_si256((__m256i *)&out[192],  &v0_3);
        qcpo__mm256_storeu_si256((__m256i *)&out[224],  &v4_3);

        w0 += 32;
        w1 += 32;
        w2 += 32;
        w3 += 32;
        w4 += 32;
        w5 += 32;
        w6 += 32;
        w7 += 32;
        out += 256;
      }

      // KC main loop multiple of 8x8
      for (; k >= 8; k -= 8) {
        __m256i v0;
        qcpo__mm256_set1_epi64x(&v0, qcp_conv_u64_s64(unaligned_load_u64(w0)));
        __m256i qcpv_h2;
        qcpo__mm256_set1_epi64x(&qcpv_h2, qcp_conv_u64_s64(unaligned_load_u64(w1)));
        {
          __m256i qcpv_t1;
          qcpo__mm256_blend_epi32(&qcpv_t1, &v0, &qcpv_h2, 0x0C);
          qcp_copy___m256i(&v0, &qcpv_t1);
        }
        __m256i qcpv_h3;
        qcpo__mm256_set1_epi64x(&qcpv_h3, qcp_conv_u64_s64(unaligned_load_u64(w2)));
        {
          __m256i qcpv_t2;
          qcpo__mm256_blend_epi32(&qcpv_t2, &v0, &qcpv_h3, 0x30);
          qcp_copy___m256i(&v0, &qcpv_t2);
        }
        __m256i qcpv_h4;
        qcpo__mm256_set1_epi64x(&qcpv_h4, qcp_conv_u64_s64(unaligned_load_u64(w3)));
        {
          __m256i qcpv_t3;
          qcpo__mm256_blend_epi32(&qcpv_t3, &v0, &qcpv_h4, 0xC0);
          qcp_copy___m256i(&v0, &qcpv_t3);
        }
        __m256i v4;
        qcpo__mm256_set1_epi64x(&v4, qcp_conv_u64_s64(unaligned_load_u64(w4)));
        __m256i qcpv_h5;
        qcpo__mm256_set1_epi64x(&qcpv_h5, qcp_conv_u64_s64(unaligned_load_u64(w5)));
        {
          __m256i qcpv_t4;
          qcpo__mm256_blend_epi32(&qcpv_t4, &v4, &qcpv_h5, 0x0C);
          qcp_copy___m256i(&v4, &qcpv_t4);
        }
        __m256i qcpv_h6;
        qcpo__mm256_set1_epi64x(&qcpv_h6, qcp_conv_u64_s64(unaligned_load_u64(w6)));
        {
          __m256i qcpv_t5;
          qcpo__mm256_blend_epi32(&qcpv_t5, &v4, &qcpv_h6, 0x30);
          qcp_copy___m256i(&v4, &qcpv_t5);
        }
        __m256i qcpv_h7;
        qcpo__mm256_set1_epi64x(&qcpv_h7, qcp_conv_u64_s64(unaligned_load_u64(w7)));
        {
          __m256i qcpv_t6;
          qcpo__mm256_blend_epi32(&qcpv_t6, &v4, &qcpv_h7, 0xC0);
          qcp_copy___m256i(&v4, &qcpv_t6);
        }


        qcpo__mm256_storeu_si256((__m256i *)&out[0],  &v0);
        qcpo__mm256_storeu_si256((__m256i *)&out[32],  &v4);

        w0 += 8;
        w1 += 8;
        w2 += 8;
        w3 += 8;
        w4 += 8;
        w5 += 8;
        w6 += 8;
        w7 += 8;
        out += 64;
      }

      // KC remainder of 1..7
      if (k != 0) {
        assert(k >= 1 && k <= 7);

        __m256i v0;
        qcpo__mm256_set1_epi64x(&v0, qcp_conv_u64_s64(safe_load_u64(w0, k)));
        __m256i qcpv_h8;
        qcpo__mm256_set1_epi64x(&qcpv_h8, qcp_conv_u64_s64(safe_load_u64(w1, k)));
        {
          __m256i qcpv_t7;
          qcpo__mm256_blend_epi32(&qcpv_t7, &v0, &qcpv_h8, 0x0C);
          qcp_copy___m256i(&v0, &qcpv_t7);
        }
        __m256i qcpv_h9;
        qcpo__mm256_set1_epi64x(&qcpv_h9, qcp_conv_u64_s64(safe_load_u64(w2, k)));
        {
          __m256i qcpv_t8;
          qcpo__mm256_blend_epi32(&qcpv_t8, &v0, &qcpv_h9, 0x30);
          qcp_copy___m256i(&v0, &qcpv_t8);
        }
        __m256i qcpv_h10;
        qcpo__mm256_set1_epi64x(&qcpv_h10, qcp_conv_u64_s64(safe_load_u64(w3, k)));
        {
          __m256i qcpv_t9;
          qcpo__mm256_blend_epi32(&qcpv_t9, &v0, &qcpv_h10, 0xC0);
          qcp_copy___m256i(&v0, &qcpv_t9);
        }
        __m256i v4;
        qcpo__mm256_set1_epi64x(&v4, qcp_conv_u64_s64(safe_load_u64(w4, k)));
        __m256i qcpv_h11;
        qcpo__mm256_set1_epi64x(&qcpv_h11, qcp_conv_u64_s64(safe_load_u64(w5, k)));
        {
          __m256i qcpv_t10;
          qcpo__mm256_blend_epi32(&qcpv_t10, &v4, &qcpv_h11, 0x0C);
          qcp_copy___m256i(&v4, &qcpv_t10);
        }
        __m256i qcpv_h12;
        qcpo__mm256_set1_epi64x(&qcpv_h12, qcp_conv_u64_s64(safe_load_u64(w6, k)));
        {
          __m256i qcpv_t11;
          qcpo__mm256_blend_epi32(&qcpv_t11, &v4, &qcpv_h12, 0x30);
          qcp_copy___m256i(&v4, &qcpv_t11);
        }
        __m256i qcpv_h13;
        qcpo__mm256_set1_epi64x(&qcpv_h13, qcp_conv_u64_s64(safe_load_u64(w7, k)));
        {
          __m256i qcpv_t12;
          qcpo__mm256_blend_epi32(&qcpv_t12, &v4, &qcpv_h13, 0xC0);
          qcp_copy___m256i(&v4, &qcpv_t12);
        }

        w0 += k;
        w1 += k;
        w2 += k;
        w3 += k;
        w4 += k;
        w5 += k;
        w6 += k;
        w7 += k;


        qcpo__mm256_storeu_si256((__m256i *)&out[0],  &v0);
        qcpo__mm256_storeu_si256((__m256i *)&out[32],  &v4);

        out += 64;
      }

      out = (int8_t*) ((uintptr_t) out + extra_bytes);
      w0 = w7;
    }

    // NC remainder (1..7)
    // Same as main loop except bias is copied and w pointers are clamped
    if XNN_UNLIKELY(n != 0) {
      assert(n >= 1 && n <= 7);
      // Clamp weight pointers for NC remainder
      const int8_t* w1 = w0 + kc;
      if XNN_UNPREDICTABLE(n < 2) {
        w1 = w0;
      }
      const int8_t* w2 = w1 + kc;
      if XNN_UNPREDICTABLE(n <= 2) {
        w2 = w1;
      }
      const int8_t* w3 = w2 + kc;
      if XNN_UNPREDICTABLE(n < 4) {
        w3 = w2;
      }
      const int8_t* w4 = w3 + kc;
      if XNN_UNPREDICTABLE(n <= 4) {
        w4 = w3;
      }
      const int8_t* w5 = w4 + kc;
      if XNN_UNPREDICTABLE(n < 6) {
        w5 = w4;
      }
      const int8_t* w6 = w5 + kc;
      if XNN_UNPREDICTABLE(n <= 6) {
        w6 = w5;
      }
      const int8_t* w7 = w6 + kc;
      if XNN_UNPREDICTABLE(n < 8) {
        w7 = w6;
      }

      if XNN_LIKELY(b != NULL) {
        size_t nb = n;
        for (nb = 0; nb < n; ++nb) {
          ((uint32_t*) out)[nb] = b[nb];
        }
        b += n;
      } else {
        __m256i qcpv_h14;
        qcpo__mm256_setzero_si256(&qcpv_h14);
        qcpo__mm256_storeu_si256((__m256i*) (out + 0), &qcpv_h14);
      }
      out += 8 * sizeof(uint32_t);



      size_t k = kc;
      // KC main loop multiple of 8x32
      for (; k >= 32; k -= 32) {
        __m256i v0_0123;
        qcpo__mm256_loadu_si256(&v0_0123, (const __m256i*) w0);
        __m256i v1_0123;
        qcpo__mm256_loadu_si256(&v1_0123, (const __m256i*) w1);
        __m256i v2_0123;
        qcpo__mm256_loadu_si256(&v2_0123, (const __m256i*) w2);
        __m256i v3_0123;
        qcpo__mm256_loadu_si256(&v3_0123, (const __m256i*) w3);
        __m256i v4_0123;
        qcpo__mm256_loadu_si256(&v4_0123, (const __m256i*) w4);
        __m256i v5_0123;
        qcpo__mm256_loadu_si256(&v5_0123, (const __m256i*) w5);
        __m256i v6_0123;
        qcpo__mm256_loadu_si256(&v6_0123, (const __m256i*) w6);
        __m256i v7_0123;
        qcpo__mm256_loadu_si256(&v7_0123, (const __m256i*) w7);

        __m256i v01_02;
        qcpo__mm256_unpacklo_epi64(&v01_02, &v0_0123, &v1_0123);
        __m256i v01_13;
        qcpo__mm256_unpackhi_epi64(&v01_13, &v0_0123, &v1_0123);
        __m256i v23_02;
        qcpo__mm256_unpacklo_epi64(&v23_02, &v2_0123, &v3_0123);
        __m256i v23_13;
        qcpo__mm256_unpackhi_epi64(&v23_13, &v2_0123, &v3_0123);
        __m256i v45_02;
        qcpo__mm256_unpacklo_epi64(&v45_02, &v4_0123, &v5_0123);
        __m256i v45_13;
        qcpo__mm256_unpackhi_epi64(&v45_13, &v4_0123, &v5_0123);
        __m256i v67_02;
        qcpo__mm256_unpacklo_epi64(&v67_02, &v6_0123, &v7_0123);
        __m256i v67_13;
        qcpo__mm256_unpackhi_epi64(&v67_13, &v6_0123, &v7_0123);


        __m256i v0_0;
        qcpo__mm256_permute2f128_si256(&v0_0, &v01_02, &v23_02, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v0_1;
        qcpo__mm256_permute2f128_si256(&v0_1, &v01_13, &v23_13, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v0_2;
        qcpo__mm256_permute2f128_si256(&v0_2, &v01_02, &v23_02, _MM_SHUFFLE(0, 3, 0, 1));
        __m256i v0_3;
        qcpo__mm256_permute2f128_si256(&v0_3, &v01_13, &v23_13, _MM_SHUFFLE(0, 3, 0, 1));
        __m256i v4_0;
        qcpo__mm256_permute2f128_si256(&v4_0, &v45_02, &v67_02, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v4_1;
        qcpo__mm256_permute2f128_si256(&v4_1, &v45_13, &v67_13, _MM_SHUFFLE(0, 2, 0, 0));
        __m256i v4_2;
        qcpo__mm256_permute2f128_si256(&v4_2, &v45_02, &v67_02, _MM_SHUFFLE(0, 3, 0, 1));
        __m256i v4_3;
        qcpo__mm256_permute2f128_si256(&v4_3, &v45_13, &v67_13, _MM_SHUFFLE(0, 3, 0, 1));


        qcpo__mm256_storeu_si256((__m256i *)&out[0],  &v0_0);
        qcpo__mm256_storeu_si256((__m256i *)&out[32],  &v4_0);
        qcpo__mm256_storeu_si256((__m256i *)&out[64],  &v0_1);
        qcpo__mm256_storeu_si256((__m256i *)&out[96],  &v4_1);
        qcpo__mm256_storeu_si256((__m256i *)&out[128],  &v0_2);
        qcpo__mm256_storeu_si256((__m256i *)&out[160],  &v4_2);
        qcpo__mm256_storeu_si256((__m256i *)&out[192],  &v0_3);
        qcpo__mm256_storeu_si256((__m256i *)&out[224],  &v4_3);

        w0 += 32;
        w1 += 32;
        w2 += 32;
        w3 += 32;
        w4 += 32;
        w5 += 32;
        w6 += 32;
        w7 += 32;
        out += 256;
      }

      // KC main loop multiple of 8x8
      for (; k >= 8; k -= 8) {
        __m256i v0;
        qcpo__mm256_set1_epi64x(&v0, qcp_conv_u64_s64(unaligned_load_u64(w0)));
        __m256i qcpv_h15;
        qcpo__mm256_set1_epi64x(&qcpv_h15, qcp_conv_u64_s64(unaligned_load_u64(w1)));
        {
          __m256i qcpv_t13;
          qcpo__mm256_blend_epi32(&qcpv_t13, &v0, &qcpv_h15, 0x0C);
          qcp_copy___m256i(&v0, &qcpv_t13);
        }
        __m256i qcpv_h16;
        qcpo__mm256_set1_epi64x(&qcpv_h16, qcp_conv_u64_s64(unaligned_load_u64(w2)));
        {
          __m256i qcpv_t14;
          qcpo__mm256_blend_epi32(&qcpv_t14, &v0, &qcpv_h16, 0x30);
          qcp_copy___m256i(&v0, &qcpv_t14);
        }
        __m256i qcpv_h17;
        qcpo__mm256_set1_epi64x(&qcpv_h17, qcp_conv_u64_s64(unaligned_load_u64(w3)));
        {
          __m256i qcpv_t15;
          qcpo__mm256_blend_epi32(&qcpv_t15, &v0, &qcpv_h17, 0xC0);
          qcp_copy___m256i(&v0, &qcpv_t15);
        }
        __m256i v4;
        qcpo__mm256_set1_epi64x(&v4, qcp_conv_u64_s64(unaligned_load_u64(w4)));
        __m256i qcpv_h18;
        qcpo__mm256_set1_epi64x(&qcpv_h18, qcp_conv_u64_s64(unaligned_load_u64(w5)));
        {
          __m256i qcpv_t16;
          qcpo__mm256_blend_epi32(&qcpv_t16, &v4, &qcpv_h18, 0x0C);
          qcp_copy___m256i(&v4, &qcpv_t16);
        }
        __m256i qcpv_h19;
        qcpo__mm256_set1_epi64x(&qcpv_h19, qcp_conv_u64_s64(unaligned_load_u64(w6)));
        {
          __m256i qcpv_t17;
          qcpo__mm256_blend_epi32(&qcpv_t17, &v4, &qcpv_h19, 0x30);
          qcp_copy___m256i(&v4, &qcpv_t17);
        }
        __m256i qcpv_h20;
        qcpo__mm256_set1_epi64x(&qcpv_h20, qcp_conv_u64_s64(unaligned_load_u64(w7)));
        {
          __m256i qcpv_t18;
          qcpo__mm256_blend_epi32(&qcpv_t18, &v4, &qcpv_h20, 0xC0);
          qcp_copy___m256i(&v4, &qcpv_t18);
        }


        qcpo__mm256_storeu_si256((__m256i *)&out[0],  &v0);
        qcpo__mm256_storeu_si256((__m256i *)&out[32],  &v4);

        w0 += 8;
        w1 += 8;
        w2 += 8;
        w3 += 8;
        w4 += 8;
        w5 += 8;
        w6 += 8;
        w7 += 8;
        out += 64;
      }

      // KC remainder of 1..7
      if (k != 0) {
        assert(k >= 1 && k <= 7);

        __m256i v0;
        qcpo__mm256_set1_epi64x(&v0, qcp_conv_u64_s64(safe_load_u64(w0, k)));
        __m256i qcpv_h21;
        qcpo__mm256_set1_epi64x(&qcpv_h21, qcp_conv_u64_s64(safe_load_u64(w1, k)));
        {
          __m256i qcpv_t19;
          qcpo__mm256_blend_epi32(&qcpv_t19, &v0, &qcpv_h21, 0x0C);
          qcp_copy___m256i(&v0, &qcpv_t19);
        }
        __m256i qcpv_h22;
        qcpo__mm256_set1_epi64x(&qcpv_h22, qcp_conv_u64_s64(safe_load_u64(w2, k)));
        {
          __m256i qcpv_t20;
          qcpo__mm256_blend_epi32(&qcpv_t20, &v0, &qcpv_h22, 0x30);
          qcp_copy___m256i(&v0, &qcpv_t20);
        }
        __m256i qcpv_h23;
        qcpo__mm256_set1_epi64x(&qcpv_h23, qcp_conv_u64_s64(safe_load_u64(w3, k)));
        {
          __m256i qcpv_t21;
          qcpo__mm256_blend_epi32(&qcpv_t21, &v0, &qcpv_h23, 0xC0);
          qcp_copy___m256i(&v0, &qcpv_t21);
        }
        __m256i v4;
        qcpo__mm256_set1_epi64x(&v4, qcp_conv_u64_s64(safe_load_u64(w4, k)));
        __m256i qcpv_h24;
        qcpo__mm256_set1_epi64x(&qcpv_h24, qcp_conv_u64_s64(safe_load_u64(w5, k)));
        {
          __m256i qcpv_t22;
          qcpo__mm256_blend_epi32(&qcpv_t22, &v4, &qcpv_h24, 0x0C);
          qcp_copy___m256i(&v4, &qcpv_t22);
        }
        __m256i qcpv_h25;
        qcpo__mm256_set1_epi64x(&qcpv_h25, qcp_conv_u64_s64(safe_load_u64(w6, k)));
        {
          __m256i qcpv_t23;
          qcpo__mm256_blend_epi32(&qcpv_t23, &v4, &qcpv_h25, 0x30);
          qcp_copy___m256i(&v4, &qcpv_t23);
        }
        __m256i qcpv_h26;
        qcpo__mm256_set1_epi64x(&qcpv_h26, qcp_conv_u64_s64(safe_load_u64(w7, k)));
        {
          __m256i qcpv_t24;
          qcpo__mm256_blend_epi32(&qcpv_t24, &v4, &qcpv_h26, 0xC0);
          qcp_copy___m256i(&v4, &qcpv_t24);
        }

        w0 += k;
        w1 += k;
        w2 += k;
        w3 += k;
        w4 += k;
        w5 += k;
        w6 += k;
        w7 += k;


        qcpo__mm256_storeu_si256((__m256i *)&out[0],  &v0);
        qcpo__mm256_storeu_si256((__m256i *)&out[32],  &v4);

        out += 64;
      }


      out = (int8_t*) ((uintptr_t) out + extra_bytes);
    }

    weights = (const int8_t*)((uintptr_t) weights + nc * kc);
    g -= 1;  /* R15: moved from the do-while condition */
    if (!(g != 0)) break;  /* R58: moved from the do-while condition */
  }
}
