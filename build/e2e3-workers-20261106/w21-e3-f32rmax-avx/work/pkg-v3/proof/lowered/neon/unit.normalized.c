// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-rminmax/simd.c.in
//   Generator: tools/xngen
//
// Copyright 2025 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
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
/* Declaration-only AArch64 NEON shim for the rule tool (contracts live in contracts/neon/qcpo_contracts.h, on the
   tool-generated out-parameter operations). float32x4_t = four 32-bit lane patterns (QCP-001: float lanes as bits);
   float32x2_t = one 64-bit register (lane k = bits [32k, 32k+32)). */
typedef struct float32x4_t { unsigned int s0; unsigned int s1; unsigned int s2; unsigned int s3; } float32x4_t;
typedef unsigned long long float32x2_t;
typedef struct int32x4_t { unsigned int s0; unsigned int s1; unsigned int s2; unsigned int s3; } int32x4_t;
typedef struct uint32x4_t { unsigned int s0; unsigned int s1; unsigned int s2; unsigned int s3; } uint32x4_t;










/* parse support only: used by unreferenced wrappers of the real f32-neon.h (removed by R20) */






































void qcp_assert(int c);
// SIMD vector type for f32 using NEON.
typedef float32x4_t xnn_simd_f32_t;
// Whether or not this architecture has native fused multiply-add support.
// The following wrapper is defined as a macro since `bits` needs to be a
// compile-time constant.
// The following wrapper is defined as a macro since `bits` needs to be a
// compile-time constant.
// The following wrapper is defined as a macro since `bits` needs to be a
// compile-time constant.
// Arithmetic operations.








static inline void xnn_max_f32(xnn_simd_f32_t *qcp_r, const xnn_simd_f32_t *qcpp_a,
                                             const xnn_simd_f32_t *qcpp_b) {
  {
    qcpo_vmaxq_f32(qcp_r, qcpp_a, qcpp_b);
    return;
  }
}






// Logical operations.








// Special functions.


// Load/store operations.
static inline void xnn_loadu_f32(xnn_simd_f32_t *qcp_r, const float* ptr) {
  {
    qcpo_vld1q_f32(qcp_r, ptr);
    return;
  }
}



static inline void xnn_set1_f32(xnn_simd_f32_t *qcp_r, float v) {
  {
    qcpo_vld1q_dup_f32(qcp_r, &v);
    return;
  }
}
// Tail load/store operations.
// TODO: Use direct load of 1,2 or 3 floats
// Consider clearing pad values to 0



static inline void load_tail_reduce_minmax_f32(
  float* max, const xnn_simd_f32_t *qcpp_vmax,
  const float* input, size_t num_elements
) {
  qcp_assert(num_elements < 4);
  float32x2_t qcpv_h1;
  qcpo_vget_low_f32(&qcpv_h1, qcpp_vmax);
  float32x2_t qcpv_h2;
  qcpo_vget_high_f32(&qcpv_h2, qcpp_vmax);
  float32x2_t result_max;
  qcpo_vmax_f32(&result_max, &qcpv_h1, &qcpv_h2);
  if (!!(num_elements & 2)) {
    float32x2_t vt;
    qcpo_vld1_f32(&vt, input);
    input += 2;
    {
      float32x2_t qcpv_t2;
      qcpo_vmax_f32(&qcpv_t2, &result_max, &vt);
      qcp_copy_float32x2_t(&result_max, &qcpv_t2);
    }
  }
  float32x2_t qcpv_dup1;
  qcp_copy_float32x2_t(&qcpv_dup1, &result_max);
  {
    float32x2_t qcpv_t1;
    qcpo_vpmax_f32(&qcpv_t1, &result_max, &qcpv_dup1);
    qcp_copy_float32x2_t(&result_max, &qcpv_t1);
  }
  if (!!(num_elements & 1)) {
    float32x2_t vt;
    qcpo_vld1_dup_f32(&vt, input);
    {
      float32x2_t qcpv_t3;
      qcpo_vmax_f32(&qcpv_t3, &result_max, &vt);
      qcp_copy_float32x2_t(&result_max, &qcpv_t3);
    }
  }
  *max = qcpo_vget_lane_f32(&result_max, 0);
}
void xnn_f32_rmax_ukernel__neon_u16_acc4(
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
  qcp_copy_float32x4_t(&vmax1, &vmax0);
  xnn_simd_f32_t vmax2;
  qcp_copy_float32x4_t(&vmax2, &vmax0);
  xnn_simd_f32_t vmax3;
  qcp_copy_float32x4_t(&vmax3, &vmax0);
  for (; batch >= 16 * sizeof(float); batch -= 16 * sizeof(float)) {
    xnn_simd_f32_t vt0;
    xnn_loadu_f32(&vt0, input + 0);
    xnn_simd_f32_t vt1;
    xnn_loadu_f32(&vt1, input + 4);
    xnn_simd_f32_t vt2;
    xnn_loadu_f32(&vt2, input + 8);
    xnn_simd_f32_t vt3;
    xnn_loadu_f32(&vt3, input + 12);
    input += 16;
    {
      xnn_simd_f32_t qcpv_t7;
      xnn_max_f32(&qcpv_t7, &vmax0, &vt0);
      qcp_copy_float32x4_t(&vmax0, &qcpv_t7);
    }
    {
      xnn_simd_f32_t qcpv_t8;
      xnn_max_f32(&qcpv_t8, &vmax1, &vt1);
      qcp_copy_float32x4_t(&vmax1, &qcpv_t8);
    }
    {
      xnn_simd_f32_t qcpv_t9;
      xnn_max_f32(&qcpv_t9, &vmax2, &vt2);
      qcp_copy_float32x4_t(&vmax2, &qcpv_t9);
    }
    {
      xnn_simd_f32_t qcpv_t10;
      xnn_max_f32(&qcpv_t10, &vmax3, &vt3);
      qcp_copy_float32x4_t(&vmax3, &qcpv_t10);
    }
  }
  {
    xnn_simd_f32_t qcpv_t4;
    xnn_max_f32(&qcpv_t4, &vmax0, &vmax1);
    qcp_copy_float32x4_t(&vmax0, &qcpv_t4);
  }
  {
    xnn_simd_f32_t qcpv_t5;
    xnn_max_f32(&qcpv_t5, &vmax2, &vmax3);
    qcp_copy_float32x4_t(&vmax2, &qcpv_t5);
  }
  {
    xnn_simd_f32_t qcpv_t6;
    xnn_max_f32(&qcpv_t6, &vmax0, &vmax2);
    qcp_copy_float32x4_t(&vmax0, &qcpv_t6);
  }
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    xnn_simd_f32_t vt;
    xnn_loadu_f32(&vt, input);
    input += 4;
    {
      xnn_simd_f32_t qcpv_t11;
      xnn_max_f32(&qcpv_t11, &vmax0, &vt);
      qcp_copy_float32x4_t(&vmax0, &qcpv_t11);
    }
  }
  load_tail_reduce_minmax_f32(
    &output[0], &vmax0,
    input, batch >> 2
  );
}
