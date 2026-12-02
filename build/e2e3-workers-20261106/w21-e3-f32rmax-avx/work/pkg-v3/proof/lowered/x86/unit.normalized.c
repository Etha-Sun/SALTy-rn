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















































// SIMD vector type for f32 using AVX.
typedef __m256 xnn_simd_f32_t;
// Mask table used for masked load/store operations.
static const int32_t mask_table_avx_f32[14] = {-1, -1, -1, -1, -1, -1, -1,
                                               0, 0, 0, 0, 0, 0, 0};
// Arithmetic operations.





static inline void xnn_max_f32(xnn_simd_f32_t *qcp_r, const xnn_simd_f32_t *qcpp_a,
                                             const xnn_simd_f32_t *qcpp_b) {
  {
    qcpo__mm256_max_ps(qcp_r, qcpp_a, qcpp_b);
    return;
  }
}






static inline float xnn_reduce_max_f32(const xnn_simd_f32_t *qcpp_a) {
  __m128 qcpv_h1;
  qcpo__mm256_castps256_ps128(&qcpv_h1, qcpp_a);
  __m128 qcpv_h2;
  qcpo__mm256_extractf128_ps(&qcpv_h2, qcpp_a, 1);
  __m128 a128;
  qcpo__mm_max_ps(&a128, &qcpv_h1, &qcpv_h2);
  __m128 qcpv_dup1;
  qcp_copy___m128(&qcpv_dup1, &a128);
  __m128 qcpv_h3;
  qcpo__mm_movehl_ps(&qcpv_h3, &a128, &qcpv_dup1);
  {
    __m128 qcpv_t1;
    qcpo__mm_max_ps(&qcpv_t1, &a128, &qcpv_h3);
    qcp_copy___m128(&a128, &qcpv_t1);
  }
  __m128 qcpv_h4;
  qcpo__mm_movehdup_ps(&qcpv_h4, &a128);
  {
    __m128 qcpv_t2;
    qcpo__mm_max_ss(&qcpv_t2, &a128, &qcpv_h4);
    qcp_copy___m128(&a128, &qcpv_t2);
  }
  return qcpo__mm_cvtss_f32(&a128);
}
// Logical operations.




// Special functions.



// Load/store operations.
static inline void xnn_loadu_f32(xnn_simd_f32_t *qcp_r, const float* ptr) {
  {
    qcpo__mm256_loadu_ps(qcp_r, ptr);
    return;
  }
}



static inline void xnn_set1_f32(xnn_simd_f32_t *qcp_r, float v) {
  {
    qcpo__mm256_set1_ps(qcp_r, v);
    return;
  }
}
// Tail load/store operations.



// Whether or not this architecture has native fused multiply-add support.



// This intrinsic is not particularly efficient. If you really need this
// intrinsic, consider using `avx2` instead.

// This intrinsic is not particularly efficient. If you really need this
// intrinsic, consider using `avx2` instead.

// This intrinsic is not particularly efficient. If you really need this
// intrinsic, consider using `avx2` instead.



static inline void load_tail_reduce_minmax_f32(
  float* max, const xnn_simd_f32_t *qcpp_vmax,
  const float* input, size_t num_elements
) {
  xnn_simd_f32_t vmax;
  qcp_copy___m256(&vmax, qcpp_vmax);
  qcp_assert(num_elements < 8);
  for (; num_elements != 0; num_elements--) {
    xnn_simd_f32_t vt;
    xnn_set1_f32(&vt, input[0]);
    input += 1;
    {
      xnn_simd_f32_t qcpv_t3;
      xnn_max_f32(&qcpv_t3, &vmax, &vt);
      qcp_copy___m256(&vmax, &qcpv_t3);
    }
  }
  *max = xnn_reduce_max_f32(&vmax);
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
  xnn_simd_f32_t vmax0;
  xnn_set1_f32(&vmax0, output[0]);
  xnn_simd_f32_t vmax1;
  qcp_copy___m256(&vmax1, &vmax0);
  xnn_simd_f32_t vmax2;
  qcp_copy___m256(&vmax2, &vmax0);
  xnn_simd_f32_t vmax3;
  qcp_copy___m256(&vmax3, &vmax0);
  for (; batch >= 32 * sizeof(float); batch -= 32 * sizeof(float)) {
    xnn_simd_f32_t vt0;
    xnn_loadu_f32(&vt0, input + 0);
    xnn_simd_f32_t vt1;
    xnn_loadu_f32(&vt1, input + 8);
    xnn_simd_f32_t vt2;
    xnn_loadu_f32(&vt2, input + 16);
    xnn_simd_f32_t vt3;
    xnn_loadu_f32(&vt3, input + 24);
    input += 32;
    {
      xnn_simd_f32_t qcpv_t7;
      xnn_max_f32(&qcpv_t7, &vmax0, &vt0);
      qcp_copy___m256(&vmax0, &qcpv_t7);
    }
    {
      xnn_simd_f32_t qcpv_t8;
      xnn_max_f32(&qcpv_t8, &vmax1, &vt1);
      qcp_copy___m256(&vmax1, &qcpv_t8);
    }
    {
      xnn_simd_f32_t qcpv_t9;
      xnn_max_f32(&qcpv_t9, &vmax2, &vt2);
      qcp_copy___m256(&vmax2, &qcpv_t9);
    }
    {
      xnn_simd_f32_t qcpv_t10;
      xnn_max_f32(&qcpv_t10, &vmax3, &vt3);
      qcp_copy___m256(&vmax3, &qcpv_t10);
    }
  }
  {
    xnn_simd_f32_t qcpv_t4;
    xnn_max_f32(&qcpv_t4, &vmax0, &vmax1);
    qcp_copy___m256(&vmax0, &qcpv_t4);
  }
  {
    xnn_simd_f32_t qcpv_t5;
    xnn_max_f32(&qcpv_t5, &vmax2, &vmax3);
    qcp_copy___m256(&vmax2, &qcpv_t5);
  }
  {
    xnn_simd_f32_t qcpv_t6;
    xnn_max_f32(&qcpv_t6, &vmax0, &vmax2);
    qcp_copy___m256(&vmax0, &qcpv_t6);
  }
  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {
    xnn_simd_f32_t vt;
    xnn_loadu_f32(&vt, input);
    input += 8;
    {
      xnn_simd_f32_t qcpv_t11;
      xnn_max_f32(&qcpv_t11, &vmax0, &vt);
      qcp_copy___m256(&vmax0, &qcpv_t11);
    }
  }
  load_tail_reduce_minmax_f32(
    &output[0], &vmax0,
    input, batch >> 2
  );
}
