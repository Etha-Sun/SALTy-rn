// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-rminmax/simd.c.in
//   Generator: tools/xngen
//
// Copyright 2025 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
void qcp_assert(int condition);
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
typedef unsigned long long uintptr_t;
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34). XNN_UNLIKELY/XNN_INLINE: the value-preserving forms
   (original: __builtin_expect(!!(c), 0); inline __attribute__((__always_inline__))). */
/* Subset of src/xnnpack/microparams.h (XNNPACK 867d5a34): the struct definition copied from the original. */
struct xnn_f32_default_params {
  char _;
};
/* Prototype-only header in the original; nothing needed here. */
// Copyright 2024 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
//
// Copyright 2024 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
//
// This header file contains portable SIMD wrappers common to AVX, AVX2, and
// FMA3. Do not include this header directly.
//
// Portable SIMD wrapper headers including this file need to implement the
// following wrappers themselves:
//
//   - xnn_cmpeq_f32
//   - xnn_fmadd_f32
//   - xnn_fmsub_f32
//   - xnn_fnmadd_f32
//   - xnn_sll_f32
//   - xnn_srl_f32
typedef struct __m256 { unsigned int s[8]; } __m256;
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef struct __m128 { unsigned int s[4]; } __m128;
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef float __m64;
static inline __attribute__((__always_inline__)) __m128 _mm_movehl_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm256_castps256_ps128(__m256 a0) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm256_extractf128_ps(__m256 a0, int a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_movehdup_ps(__m128 a0) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) float _mm_cvtss_f32(__m128 a0) { return 0.0f; }
static inline __attribute__((__always_inline__)) __m128 _mm_min_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_max_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_add_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_min_ss(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_max_ss(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_add_ss(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) void _mm_storeu_ps(float* a0, __m128 a1) { }
static inline __attribute__((__always_inline__)) void _mm_store_ss(float* a0, __m128 a1) { }
static inline __attribute__((__always_inline__)) void _mm_storel_pi(__m64* a0, __m128 a1) { }
static inline __attribute__((__always_inline__)) __m256 _mm256_set1_ps(float a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_and_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_xor_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_or_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_andnot_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_sub_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_add_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_mul_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_div_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_min_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_max_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) void _mm256_storeu_ps(float* a0, __m256 a1) { }
static inline __attribute__((__always_inline__)) void _mm256_store_ps(float* a0, __m256 a1) { }
static inline __attribute__((__always_inline__)) __m256 _mm256_sqrt_ps(__m256 a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_setzero_ps(void) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_set1_epi32(int a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_rsqrt_ps(__m256 a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_round_ps(__m256 a0, int a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_rcp_ps(__m256 a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_maskload_ps(const float* a0, __m256i a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_loadu_si256(const __m256i* a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_loadu_ps(const float* a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_load_ps(const float* a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_castsi256_ps(__m256i a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_cmp_ps(__m256 a0, __m256 a1, int a2) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_castps_si256(__m256 a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_castsi128_si256(__m128i a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm256_castsi256_si128(__m256i a0) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm256_extractf128_si256(__m256i a0, int a1) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_insertf128_si256(__m256i a0, __m128i a1, int a2) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm_slli_epi32(__m128i a0, int a1) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm_srai_epi32(__m128i a0, int a1) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm_srli_epi32(__m128i a0, int a1) { __m128i r; return r; }
// SIMD vector type for f32 using AVX.
typedef __m256 xnn_simd_f32_t;
// Mask table used for masked load/store operations.
static const int32_t mask_table_avx_f32[14] = {-1, -1, -1, -1, -1, -1, -1,
                                               0, 0, 0, 0, 0, 0, 0};
// Arithmetic operations.
static inline xnn_simd_f32_t xnn_zero_f32() { return _mm256_setzero_ps(); }
static inline xnn_simd_f32_t xnn_add_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_add_ps(a, b);
}
static inline xnn_simd_f32_t xnn_mul_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_mul_ps(a, b);
}
static inline xnn_simd_f32_t xnn_sub_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_sub_ps(a, b);
}
static inline xnn_simd_f32_t xnn_div_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_div_ps(a, b);
}
static inline xnn_simd_f32_t xnn_max_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_max_ps(a, b);
}
static inline xnn_simd_f32_t xnn_min_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_min_ps(a, b);
}
static inline xnn_simd_f32_t xnn_abs_f32(xnn_simd_f32_t a) {
  const xnn_simd_f32_t vnonsign_mask = _mm256_castsi256_ps(_mm256_set1_epi32(0x7FFFFFFFUL));;
  return _mm256_and_ps(a, vnonsign_mask);
}
static inline xnn_simd_f32_t xnn_neg_f32(xnn_simd_f32_t a) {
  return xnn_sub_f32(xnn_zero_f32(), a);
}
static inline xnn_simd_f32_t xnn_round_f32(xnn_simd_f32_t a) {
  return _mm256_round_ps(a, 0x00 | 0x08);
}
static inline float xnn_reduce_add_f32(xnn_simd_f32_t a) {
  __m128 a128 = _mm_add_ps(_mm256_castps256_ps128(a), _mm256_extractf128_ps(a, 1));
  a128 = _mm_add_ps(a128, _mm_movehl_ps(a128, a128));
  a128 = _mm_add_ss(a128, _mm_movehdup_ps(a128));
  return _mm_cvtss_f32(a128);
}
static inline float xnn_reduce_min_f32(xnn_simd_f32_t a) {
  __m128 a128 = _mm_min_ps(_mm256_castps256_ps128(a), _mm256_extractf128_ps(a, 1));
  a128 = _mm_min_ps(a128, _mm_movehl_ps(a128, a128));
  a128 = _mm_min_ss(a128, _mm_movehdup_ps(a128));
  return _mm_cvtss_f32(a128);
}
static inline float xnn_reduce_max_f32(xnn_simd_f32_t a) {
  __m128 a128 = _mm_max_ps(_mm256_castps256_ps128(a), _mm256_extractf128_ps(a, 1));
  a128 = _mm_max_ps(a128, _mm_movehl_ps(a128, a128));
  a128 = _mm_max_ss(a128, _mm_movehdup_ps(a128));
  return _mm_cvtss_f32(a128);
}
// Logical operations.
static inline xnn_simd_f32_t xnn_and_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_and_ps(a, b);
}
static inline xnn_simd_f32_t xnn_or_f32(xnn_simd_f32_t a,
                                            xnn_simd_f32_t b) {
  return _mm256_or_ps(a, b);
}
static inline xnn_simd_f32_t xnn_xor_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return _mm256_xor_ps(a, b);
}
static inline xnn_simd_f32_t xnn_andnot_f32(xnn_simd_f32_t a,
                                                xnn_simd_f32_t b) {
  return _mm256_andnot_ps(a, b);
}
// Special functions.
static inline xnn_simd_f32_t xnn_rcp_f32(xnn_simd_f32_t a) {
  return _mm256_rcp_ps(a);
}
static inline xnn_simd_f32_t xnn_rsqrt_f32(xnn_simd_f32_t a) {
  return _mm256_rsqrt_ps(a);
}
static inline xnn_simd_f32_t xnn_sqrt_f32(xnn_simd_f32_t a) {
  return _mm256_sqrt_ps(a);
}
// Load/store operations.
static inline xnn_simd_f32_t xnn_loadu_f32(const float* ptr) {
  return _mm256_loadu_ps(ptr);
}
static inline xnn_simd_f32_t xnn_load_f32(const float* ptr) {
  return _mm256_load_ps(ptr);
}
static inline void xnn_storeu_f32(float* ptr, xnn_simd_f32_t v) {
  _mm256_storeu_ps(ptr, v);
}
static inline void xnn_store_f32(float* ptr, xnn_simd_f32_t v) {
  _mm256_store_ps(ptr, v);
}
static inline xnn_simd_f32_t xnn_set1_f32(float v) {
  return _mm256_set1_ps(v);
}
// Tail load/store operations.
static inline xnn_simd_f32_t xnn_load_tail_f32(const float* input,
                                                   size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 8);
  const __m256i vmask = _mm256_loadu_si256(
      (const __m256i*)(&mask_table_avx_f32[7] - num_elements));
  return _mm256_maskload_ps(input, vmask);
}
static inline xnn_simd_f32_t xnn_load_tail_safe_f32(const float* input,
                                                        size_t num_elements) {
  return xnn_load_tail_f32(input, num_elements);
}
static inline void xnn_store_tail_f32(float* output, xnn_simd_f32_t v,
                                          size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 8);
  __m128 v_lo = _mm256_castps256_ps128(v);
  if (num_elements & 4) {
    _mm_storeu_ps(output, v_lo);
    v_lo = _mm256_extractf128_ps(v, 1);
    output += 4;
  }
  if (num_elements & 2) {
    _mm_storel_pi((__m64*)output, v_lo);
    v_lo = _mm_movehl_ps(v_lo, v_lo);
    output += 2;
  }
  if (num_elements & 1) {
    _mm_store_ss(output, v_lo);
  }
}
// Whether or not this architecture has native fused multiply-add support.
static inline xnn_simd_f32_t xnn_fmadd_f32(xnn_simd_f32_t a,
                                               xnn_simd_f32_t b,
                                               xnn_simd_f32_t c) {
  return _mm256_add_ps(_mm256_mul_ps(a, b), c);
}
static inline xnn_simd_f32_t xnn_fnmadd_f32(xnn_simd_f32_t a,
                                                xnn_simd_f32_t b,
                                                xnn_simd_f32_t c) {
  return _mm256_sub_ps(c, _mm256_mul_ps(a, b));
}
static inline xnn_simd_f32_t xnn_fmsub_f32(xnn_simd_f32_t a,
                                               xnn_simd_f32_t b,
                                               xnn_simd_f32_t c) {
  return _mm256_sub_ps(_mm256_mul_ps(a, b), c);
}
// This intrinsic is not particularly efficient. If you really need this
// intrinsic, consider using `avx2` instead.
static inline xnn_simd_f32_t xnn_sll_f32(xnn_simd_f32_t a, uint8_t bits) {
  __m128i a_lo = _mm256_castsi256_si128(_mm256_castps_si256(a));
  __m128i a_hi = _mm256_extractf128_si256(_mm256_castps_si256(a), 1);
  __m128i res_lo = _mm_slli_epi32(a_lo, bits);
  __m128i res_hi = _mm_slli_epi32(a_hi, bits);
  return _mm256_castsi256_ps(
      _mm256_insertf128_si256(_mm256_castsi128_si256(res_lo), res_hi, 1));
}
// This intrinsic is not particularly efficient. If you really need this
// intrinsic, consider using `avx2` instead.
static inline xnn_simd_f32_t xnn_srl_f32(xnn_simd_f32_t a, uint8_t bits) {
  __m128i a_lo = _mm256_castsi256_si128(_mm256_castps_si256(a));
  __m128i a_hi = _mm256_extractf128_si256(_mm256_castps_si256(a), 1);
  __m128i res_lo = _mm_srli_epi32(a_lo, bits);
  __m128i res_hi = _mm_srli_epi32(a_hi, bits);
  return _mm256_castsi256_ps(
      _mm256_insertf128_si256(_mm256_castsi128_si256(res_lo), res_hi, 1));
}
// This intrinsic is not particularly efficient. If you really need this
// intrinsic, consider using `avx2` instead.
static inline xnn_simd_f32_t xnn_sra_f32(xnn_simd_f32_t a, uint8_t bits) {
  __m128i a_lo = _mm256_castsi256_si128(_mm256_castps_si256(a));
  __m128i a_hi = _mm256_extractf128_si256(_mm256_castps_si256(a), 1);
  __m128i res_lo = _mm_srai_epi32(a_lo, bits);
  __m128i res_hi = _mm_srai_epi32(a_hi, bits);
  return _mm256_castsi256_ps(
      _mm256_insertf128_si256(_mm256_castsi128_si256(res_lo), res_hi, 1));
}
static inline xnn_simd_f32_t xnn_cmpeq_f32(xnn_simd_f32_t a,
                                               xnn_simd_f32_t b) {
  return _mm256_cmp_ps(a, b, 0x00);
}
static inline xnn_simd_f32_t xnn_cmpneq_f32(xnn_simd_f32_t a,
  xnn_simd_f32_t b) {
return _mm256_cmp_ps(a, b, 0x0C);
}
static inline void load_tail_reduce_minmax_f32(
  float* max, xnn_simd_f32_t vmax,
  const float* input, size_t num_elements
) {
  qcp_assert(num_elements < 8);
  for (; num_elements != 0; num_elements--) {
    const xnn_simd_f32_t vt = xnn_set1_f32(input[0]);
    input += 1;
    vmax = xnn_max_f32(vmax, vt);
  }
  *max = xnn_reduce_max_f32(vmax);
}
void xnn_f32_rmax_ukernel__avx_u32_acc4(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params)
{
  qcp_assert(batch != 0);
  qcp_assert(batch % sizeof(float) == 0);
  qcp_assert(input != ((void*)0));
  qcp_assert(output != ((void*)0));
  xnn_simd_f32_t vmax0 = xnn_set1_f32(output[0]);
  xnn_simd_f32_t vmax1 = vmax0;
  xnn_simd_f32_t vmax2 = vmax0;
  xnn_simd_f32_t vmax3 = vmax0;
  for (; batch >= 32 * sizeof(float); batch -= 32 * sizeof(float)) {
    const xnn_simd_f32_t vt0 = xnn_loadu_f32(input + 0);
    const xnn_simd_f32_t vt1 = xnn_loadu_f32(input + 8);
    const xnn_simd_f32_t vt2 = xnn_loadu_f32(input + 16);
    const xnn_simd_f32_t vt3 = xnn_loadu_f32(input + 24);
    input += 32;
    vmax0 = xnn_max_f32(vmax0, vt0);
    vmax1 = xnn_max_f32(vmax1, vt1);
    vmax2 = xnn_max_f32(vmax2, vt2);
    vmax3 = xnn_max_f32(vmax3, vt3);
  }
  vmax0 = xnn_max_f32(vmax0, vmax1);
  vmax2 = xnn_max_f32(vmax2, vmax3);
  vmax0 = xnn_max_f32(vmax0, vmax2);
  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {
    const xnn_simd_f32_t vt = xnn_loadu_f32(input);
    input += 8;
    vmax0 = xnn_max_f32(vmax0, vt);
  }
  load_tail_reduce_minmax_f32(
    &output[0], vmax0,
    input, batch >> 2
  );
}
