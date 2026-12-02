// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/x32-transposec/avx.c.in
//   Generator: tools/xngen
//
// Copyright 2022 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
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
/* Vekto C shim for the AVX intrinsics used by XNNPACK x64-transposec-4x4-reuse-multi-avx (declarations only;
   the contracts are in the shared contract library, register layouts as in x86_contracts.h). */
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef struct __m256d { unsigned int s[8]; } __m256d;
typedef struct __m128d { unsigned int s[4]; } __m128d;
typedef __m256i __m256i_u;












/* [VEKTO-M] assert is compiled out (NDEBUG build of XNNPACK); the asserted conditions are part of the input domain of the contract. */
inline static size_t min(size_t a, size_t b) {
  return (!!(b < a)) ? b : a;
}
inline static size_t doz(size_t a, size_t b) {
  return (!!(b < a)) ? a - b : 0;
}
inline static size_t round_down_po2(size_t n, size_t q) {
  ((void) 0);
  return n & -q;
}
void xnn_x64_transposec_ukernel__4x4_reuse_multi_avx(
    const uint64_t* input,
    uint64_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
{
  const int64_t mask_table[7] = {-1, -1, -1, -1, 0, 0, 0};
  ((void) 0);
  ((void) 0);
  const size_t tile_height = 4;
  const size_t tile_width = 4;
  const size_t tile_hbytes = tile_height * sizeof(double);
  const size_t tile_wbytes = tile_width * sizeof(double);
  const size_t input_reset = tile_wbytes - round_down_po2(block_height, tile_height) * input_stride;
  const size_t output_reset = tile_width * output_stride - round_down_po2(block_height, 2) * sizeof(double);
  const double* i0 = (const double*) input;
  double* o0 = (double*) output;
  while (1) {
    double* o1 = (double*) (block_width < 2 ? o0 : (double*) ((uintptr_t) o0 + output_stride));
    double* o2 = (double*) (block_width <= 2 ? o0 : (double*) ((uintptr_t) o1 + output_stride));
    double* o3 = (double*) (block_width < 4 ? o0 : (double*) ((uintptr_t) o2 + output_stride));
    const size_t rem = min(block_width - 1, 3);
    __m256i vmask;
    qcpo__mm256_loadu_si256(&vmask, (const __m256i*) ((uintptr_t) &mask_table[rem ^ 3]));
    size_t bh = block_height;
    for (; bh >= 4; bh -= 4) {
      __m256d v2_0;
      qcpo__mm256_maskload_pd(&v2_0, i0, &vmask);
      i0 = (double*) ((uintptr_t) i0 + input_stride);
      __m256d v2_1;
      qcpo__mm256_maskload_pd(&v2_1, i0, &vmask);
      i0 = (double*) ((uintptr_t) i0 + input_stride);
      __m256d v2_2;
      qcpo__mm256_maskload_pd(&v2_2, i0, &vmask);
      i0 = (double*) ((uintptr_t) i0 + input_stride);
      __m256d v2_3;
      qcpo__mm256_maskload_pd(&v2_3, i0, &vmask);
      i0 = (double*) ((uintptr_t) i0 + input_stride);
      __m256d v1_0;
      qcpo__mm256_unpacklo_pd(&v1_0, &v2_0, &v2_1);
      __m256d v1_1;
      qcpo__mm256_unpackhi_pd(&v1_1, &v2_0, &v2_1);
      __m256d v1_2;
      qcpo__mm256_unpacklo_pd(&v1_2, &v2_2, &v2_3);
      __m256d v1_3;
      qcpo__mm256_unpackhi_pd(&v1_3, &v2_2, &v2_3);
      __m128d qcpv_h1;
      qcpo__mm256_castpd256_pd128(&qcpv_h1, &v1_2);
      __m256d v0_0;
      qcpo__mm256_insertf128_pd(&v0_0, &v1_0, &qcpv_h1, 1);
      __m256d v0_2;
      qcpo__mm256_permute2f128_pd(&v0_2, &v1_0, &v1_2, 0x31);
      __m128d qcpv_h2;
      qcpo__mm256_castpd256_pd128(&qcpv_h2, &v1_3);
      __m256d v0_1;
      qcpo__mm256_insertf128_pd(&v0_1, &v1_1, &qcpv_h2, 1);
      __m256d v0_3;
      qcpo__mm256_permute2f128_pd(&v0_3, &v1_1, &v1_3, 0x31);
      qcpo__mm256_storeu_pd(o3, &v0_3);
      o3 = (double*) ((uintptr_t) o3 + tile_hbytes);
      qcpo__mm256_storeu_pd(o2, &v0_2);
      o2 = (double*) ((uintptr_t) o2 + tile_hbytes);
      qcpo__mm256_storeu_pd(o1, &v0_1);
      o1 = (double*) ((uintptr_t) o1 + tile_hbytes);
      qcpo__mm256_storeu_pd(o0, &v0_0);
      o0 = (double*) ((uintptr_t) o0 + tile_hbytes);
    }
    if (bh != 0) {
      __m256d v2_0;
      qcpo__mm256_maskload_pd(&v2_0, i0, &vmask);
      const double *i1 = (const double*) ((uintptr_t) i0 + input_stride);
      if (!!(bh < 2)) {
        i1 = i0;
      }
      __m256d v2_1;
      qcpo__mm256_maskload_pd(&v2_1, i1, &vmask);
      const double *i2 = (const double*) ((uintptr_t) i1 + input_stride);
      if (!!(bh <= 2)) {
        i2 = i1;
      }
      __m256d v2_2;
      qcpo__mm256_maskload_pd(&v2_2, i2, &vmask);
      __m256d v2_3;
      qcpo__mm256_undefined_pd(&v2_3);
      __m256d v1_0;
      qcpo__mm256_unpacklo_pd(&v1_0, &v2_0, &v2_1);
      __m256d v1_1;
      qcpo__mm256_unpackhi_pd(&v1_1, &v2_0, &v2_1);
      __m256d v1_2;
      qcpo__mm256_unpacklo_pd(&v1_2, &v2_2, &v2_3);
      __m256d v1_3;
      qcpo__mm256_unpackhi_pd(&v1_3, &v2_2, &v2_3);
      __m128d qcpv_h3;
      qcpo__mm256_castpd256_pd128(&qcpv_h3, &v1_2);
      __m256d v0_0;
      qcpo__mm256_insertf128_pd(&v0_0, &v1_0, &qcpv_h3, 1);
      __m256d v0_2;
      qcpo__mm256_permute2f128_pd(&v0_2, &v1_0, &v1_2, 0x31);
      __m128d qcpv_h4;
      qcpo__mm256_castpd256_pd128(&qcpv_h4, &v1_3);
      __m256d v0_1;
      qcpo__mm256_insertf128_pd(&v0_1, &v1_1, &qcpv_h4, 1);
      __m256d v0_3;
      qcpo__mm256_permute2f128_pd(&v0_3, &v1_1, &v1_3, 0x31);
      __m128d v0_0_lo;
      qcpo__mm256_castpd256_pd128(&v0_0_lo, &v0_0);
      __m128d v0_1_lo;
      qcpo__mm256_castpd256_pd128(&v0_1_lo, &v0_1);
      __m128d v0_2_lo;
      qcpo__mm256_castpd256_pd128(&v0_2_lo, &v0_2);
      __m128d v0_3_lo;
      qcpo__mm256_castpd256_pd128(&v0_3_lo, &v0_3);
      if (bh & 2) {
        qcpo__mm_storeu_pd(o3, &v0_3_lo);
        qcpo__mm256_extractf128_pd(&v0_3_lo, &v0_3, 1);
        o3 += 2;
        qcpo__mm_storeu_pd(o2, &v0_2_lo);
        qcpo__mm256_extractf128_pd(&v0_2_lo, &v0_2, 1);
        o2 += 2;
        qcpo__mm_storeu_pd(o1, &v0_1_lo);
        qcpo__mm256_extractf128_pd(&v0_1_lo, &v0_1, 1);
        o1 += 2;
        qcpo__mm_storeu_pd(o0, &v0_0_lo);
        qcpo__mm256_extractf128_pd(&v0_0_lo, &v0_0, 1);
        o0 += 2;
      }
      if (bh & 1) {
        qcpo__mm_storel_pd(o3, &v0_3_lo);
        qcpo__mm_storel_pd(o2, &v0_2_lo);
        qcpo__mm_storel_pd(o1, &v0_1_lo);
        qcpo__mm_storel_pd(o0, &v0_0_lo);
      }
    }
    i0 = (const double*) ((uintptr_t) i0 + input_reset);
    o0 = (double*) ((uintptr_t) o0 + output_reset);
    block_width = doz(block_width, tile_width);
    if (!(block_width != 0)) break;  /* R58: moved from the do-while condition */
  }
}
