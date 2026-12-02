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
float32x4_t vld1q_dup_f32(const float *p);
float32x4_t vld1q_f32(const float *p);
float32x4_t vmaxq_f32(float32x4_t a, float32x4_t b);
float32x2_t vget_low_f32(float32x4_t a);
float32x2_t vget_high_f32(float32x4_t a);
float32x2_t vmax_f32(float32x2_t a, float32x2_t b);
float32x2_t vpmax_f32(float32x2_t a, float32x2_t b);
float32x2_t vld1_f32(const float *p);
float32x2_t vld1_dup_f32(const float *p);
float vget_lane_f32(float32x2_t a, int lane);
/* parse support only: used by unreferenced wrappers of the real f32-neon.h (removed by R20) */
float32x4_t vaddq_f32(float32x4_t a, float32x4_t b);
float32x4_t vsubq_f32(float32x4_t a, float32x4_t b);
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b);
float32x4_t vminq_f32(float32x4_t a, float32x4_t b);
float32x4_t vrecpeq_f32(float32x4_t a);
float32x4_t vrecpsq_f32(float32x4_t a, float32x4_t b);
float32x4_t vabsq_f32(float32x4_t a);
float32x4_t vnegq_f32(float32x4_t a);
float32x4_t vdivq_f32(float32x4_t a, float32x4_t b);
float32x4_t vfmaq_f32(float32x4_t a, float32x4_t b, float32x4_t c);
float32x4_t vfmsq_f32(float32x4_t a, float32x4_t b, float32x4_t c);
float32x4_t vrndnq_f32(float32x4_t a);
float32x4_t vrsqrteq_f32(float32x4_t a);
float32x4_t vdupq_n_f32(float v);
float32x4_t vcvtq_f32_s32(int32x4_t a);
int32x4_t vcvtq_s32_f32(float32x4_t a);
float32x4_t vreinterpretq_f32_s32(int32x4_t a);
float32x4_t vreinterpretq_f32_u32(uint32x4_t a);
int32x4_t vreinterpretq_s32_f32(float32x4_t a);
uint32x4_t vreinterpretq_u32_f32(float32x4_t a);
int32x4_t vandq_s32(int32x4_t a, int32x4_t b);
int32x4_t vorrq_s32(int32x4_t a, int32x4_t b);
int32x4_t veorq_s32(int32x4_t a, int32x4_t b);
uint32x4_t vmvnq_u32(uint32x4_t a);
uint32x4_t vdupq_n_u32(unsigned int v);
uint32x4_t vcaltq_f32(float32x4_t a, float32x4_t b);
uint32x4_t vceqq_f32(float32x4_t a, float32x4_t b);
uint32x4_t vshlq_n_u32(uint32x4_t a, int n);
uint32x4_t vshrq_n_u32(uint32x4_t a, int n);
int32x4_t vshrq_n_s32(int32x4_t a, int n);
float vaddvq_f32(float32x4_t a);
float vmaxvq_f32(float32x4_t a);
float vminvq_f32(float32x4_t a);
float32x2_t vpadd_f32(float32x2_t a, float32x2_t b);
float32x2_t vpmin_f32(float32x2_t a, float32x2_t b);
void vst1q_f32(float *p, float32x4_t a);
void vst1_f32(float *p, float32x2_t a);
void vst1_lane_f32(float *p, float32x2_t a, int lane);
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
static inline xnn_simd_f32_t xnn_zero_f32() { return vdupq_n_f32(0.f); }
static inline xnn_simd_f32_t xnn_add_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vaddq_f32(a, b);
}
static inline xnn_simd_f32_t xnn_mul_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vmulq_f32(a, b);
}
static inline xnn_simd_f32_t xnn_sub_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vsubq_f32(a, b);
}
static inline xnn_simd_f32_t xnn_fmadd_f32(xnn_simd_f32_t a,
                                               xnn_simd_f32_t b,
                                               xnn_simd_f32_t c) {
  return vaddq_f32(vmulq_f32(a, b), c);
}
static inline xnn_simd_f32_t xnn_fnmadd_f32(xnn_simd_f32_t a,
                                                xnn_simd_f32_t b,
                                                xnn_simd_f32_t c) {
  return vsubq_f32(c, vmulq_f32(a, b));
}
static inline xnn_simd_f32_t xnn_fmsub_f32(xnn_simd_f32_t a,
                                               xnn_simd_f32_t b,
                                               xnn_simd_f32_t c) {
  return vsubq_f32(vmulq_f32(a, b), c);
}
static inline xnn_simd_f32_t xnn_div_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  float32x4_t rb = vrecpeq_f32(b);
  rb = vmulq_f32(rb, vrecpsq_f32(rb, b));
  rb = vmulq_f32(rb, vrecpsq_f32(rb, b));
  return vmulq_f32(vmulq_f32(a, rb), vrecpsq_f32(rb, b));
}
static inline xnn_simd_f32_t xnn_max_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vmaxq_f32(a, b);
}
static inline xnn_simd_f32_t xnn_min_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vminq_f32(a, b);
}
static inline xnn_simd_f32_t xnn_abs_f32(xnn_simd_f32_t a) {
  return vabsq_f32(a);
}
static inline xnn_simd_f32_t xnn_neg_f32(xnn_simd_f32_t a) {
  return vnegq_f32(a);
}
static inline float xnn_reduce_add_f32(xnn_simd_f32_t a) {
  float32x2_t b = vpadd_f32(vget_low_f32(a), vget_high_f32(a));
  b = vpadd_f32(b, b);
  return vget_lane_f32(b, 0);
}
static inline float xnn_reduce_min_f32(xnn_simd_f32_t a) {
  float32x2_t b = vpmin_f32(vget_low_f32(a), vget_high_f32(a));
  b = vpmin_f32(b, b);
  return vget_lane_f32(b, 0);
}
static inline float xnn_reduce_max_f32(xnn_simd_f32_t a) {
  float32x2_t b = vpmax_f32(vget_low_f32(a), vget_high_f32(a));
  b = vpmax_f32(b, b);
  return vget_lane_f32(b, 0);
}
// Logical operations.
static inline xnn_simd_f32_t xnn_and_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vreinterpretq_f32_s32(
      vandq_s32(vreinterpretq_s32_f32(a), vreinterpretq_s32_f32(b)));
}
static inline xnn_simd_f32_t xnn_or_f32(xnn_simd_f32_t a,
                                            xnn_simd_f32_t b) {
  return vreinterpretq_f32_s32(
      vorrq_s32(vreinterpretq_s32_f32(a), vreinterpretq_s32_f32(b)));
}
static inline xnn_simd_f32_t xnn_xor_f32(xnn_simd_f32_t a,
                                             xnn_simd_f32_t b) {
  return vreinterpretq_f32_s32(
      veorq_s32(vreinterpretq_s32_f32(a), vreinterpretq_s32_f32(b)));
}
static inline xnn_simd_f32_t xnn_not_f32(xnn_simd_f32_t a) {
  return vreinterpretq_f32_u32(vmvnq_u32(vreinterpretq_u32_f32(a)));
}
static inline xnn_simd_f32_t xnn_andnot_f32(xnn_simd_f32_t a,
                                                xnn_simd_f32_t b) {
  return xnn_and_f32(xnn_not_f32(a), b);
}
static inline xnn_simd_f32_t xnn_cmpeq_f32(xnn_simd_f32_t a,
                                               xnn_simd_f32_t b) {
  return vreinterpretq_f32_u32(vceqq_f32(a, b));
}
static inline xnn_simd_f32_t xnn_cmpneq_f32(xnn_simd_f32_t a,
                                                xnn_simd_f32_t b) {
  return vreinterpretq_f32_u32(vmvnq_u32(vceqq_f32(a, b)));
}
static inline xnn_simd_f32_t xnn_round_f32(xnn_simd_f32_t a) {
  return vrndnq_f32(a);
}
// Special functions.
static inline xnn_simd_f32_t xnn_rcp_f32(xnn_simd_f32_t a) {
  return vrecpeq_f32(a);
}
static inline xnn_simd_f32_t xnn_rsqrt_f32(xnn_simd_f32_t a) {
  return vrsqrteq_f32(a);
}
// Load/store operations.
static inline xnn_simd_f32_t xnn_loadu_f32(const float* ptr) {
  return vld1q_f32(ptr);
}
static inline xnn_simd_f32_t xnn_load_f32(const float* ptr) {
  return vld1q_f32(ptr);
}
static inline void xnn_storeu_f32(float* ptr, xnn_simd_f32_t v) {
  vst1q_f32(ptr, v);
}
static inline void xnn_store_f32(float* ptr, xnn_simd_f32_t v) {
  vst1q_f32(ptr, v);
}
static inline xnn_simd_f32_t xnn_set1_f32(float v) {
  return vld1q_dup_f32(&v);
}
// Tail load/store operations.
// TODO: Use direct load of 1,2 or 3 floats
// Consider clearing pad values to 0
static inline xnn_simd_f32_t xnn_load_tail_safe_f32(const float* input,
                                                        size_t num_elements) {
  qcp_assert(num_elements <= 4);
  __attribute__((__aligned__(16))) float padded[4];
  float* dst = padded;
  switch (num_elements) {
    case 4:
      *dst++ = *input++;
      __attribute__((fallthrough));
    case 3:
      *dst++ = *input++;
      __attribute__((fallthrough));
    case 2:
      *dst++ = *input++;
      __attribute__((fallthrough));
    case 1:
      *dst++ = *input++;
      __attribute__((fallthrough));
    default:
      break;
  }
  return vld1q_f32(padded);
}
static inline xnn_simd_f32_t
xnn_load_tail_f32(const float* input, size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 4);
  return vld1q_f32(input);
}
static inline void xnn_store_tail_f32(float* output, xnn_simd_f32_t v,
                                          size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 4);
  float32x2_t v_low = vget_low_f32(v);
  if (num_elements & 2) {
    vst1_f32(output, v_low);
    output += 2;
    v_low = vget_high_f32(v);
  }
  if (num_elements & 1) {
    vst1_lane_f32(output, v_low, 0);
  }
}
static inline void load_tail_reduce_minmax_f32(
  float* max, xnn_simd_f32_t vmax,
  const float* input, size_t num_elements
) {
  qcp_assert(num_elements < 4);
  float32x2_t result_max =
      vmax_f32(vget_low_f32(vmax), vget_high_f32(vmax));
  if (!!(num_elements & 2)) {
    const float32x2_t vt = vld1_f32(input);
    input += 2;
    result_max = vmax_f32(result_max, vt);
  }
  result_max = vpmax_f32(result_max, result_max);
  if (!!(num_elements & 1)) {
    const float32x2_t vt = vld1_dup_f32(input);
    result_max = vmax_f32(result_max, vt);
  }
  *max = vget_lane_f32(result_max, 0);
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
  xnn_simd_f32_t vmax0 = xnn_set1_f32(output[0]);
  xnn_simd_f32_t vmax1 = vmax0;
  xnn_simd_f32_t vmax2 = vmax0;
  xnn_simd_f32_t vmax3 = vmax0;
  for (; batch >= 16 * sizeof(float); batch -= 16 * sizeof(float)) {
    const xnn_simd_f32_t vt0 = xnn_loadu_f32(input + 0);
    const xnn_simd_f32_t vt1 = xnn_loadu_f32(input + 4);
    const xnn_simd_f32_t vt2 = xnn_loadu_f32(input + 8);
    const xnn_simd_f32_t vt3 = xnn_loadu_f32(input + 12);
    input += 16;
    vmax0 = xnn_max_f32(vmax0, vt0);
    vmax1 = xnn_max_f32(vmax1, vt1);
    vmax2 = xnn_max_f32(vmax2, vt2);
    vmax3 = xnn_max_f32(vmax3, vt3);
  }
  vmax0 = xnn_max_f32(vmax0, vmax1);
  vmax2 = xnn_max_f32(vmax2, vmax3);
  vmax0 = xnn_max_f32(vmax0, vmax2);
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    const xnn_simd_f32_t vt = xnn_loadu_f32(input);
    input += 4;
    vmax0 = xnn_max_f32(vmax0, vt);
  }
  load_tail_reduce_minmax_f32(
    &output[0], vmax0,
    input, batch >> 2
  );
}
