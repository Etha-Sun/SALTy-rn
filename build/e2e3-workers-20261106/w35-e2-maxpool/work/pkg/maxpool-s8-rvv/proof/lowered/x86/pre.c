// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/f32-maxpool/maxpool.c.in
//   Generator: tools/xngen
//
// Copyright 2025 Google LLC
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
typedef long long ptrdiff_t;
// On some architectures, we have max(u8, u8) but not max(s8, s8). We can emulate max(s8, s8) on these architectures by
// xoring with the sign bit mask.
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34), x86-64 gcc/clang branches: values copied from the original. */
/* Subset of src/xnnpack/microparams.h (XNNPACK 867d5a34): struct definitions copied from the original (lines 135-147). */
struct xnn_s8_minmax_params {
  struct {
    int32_t min;
    int32_t max;
  } scalar;
};
struct xnn_u8_minmax_params {
  struct {
    uint32_t min;
    uint32_t max;
  } scalar;
};
// Copyright 2024 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
//
typedef long long __m128i __attribute__((__vector_size__(16)));
typedef long long __m128i_u __attribute__((__vector_size__(16), __aligned__(1)));
__m128i _mm_max_epi8(__m128i a, __m128i b);
__m128i _mm_min_epi8(__m128i a, __m128i b);
__m128i _mm_max_epu8(__m128i a, __m128i b);
__m128i _mm_min_epu8(__m128i a, __m128i b);
__m128i _mm_add_epi8(__m128i a, __m128i b);
__m128i _mm_set1_epi8(char a);
__m128i _mm_xor_si128(__m128i a, __m128i b);
__m128i _mm_loadu_si128(__m128i_u const *p);
__m128i _mm_load_si128(__m128i const *p);
void _mm_storeu_si128(__m128i_u *p, __m128i a);
void _mm_store_si128(__m128i *p, __m128i a);
void _mm_storel_epi64(__m128i_u *p, __m128i a);
__m128i _mm_unpackhi_epi64(__m128i a, __m128i b);
__m128i _mm_srli_epi64(__m128i a, int imm);
__m128i _mm_srli_epi32(__m128i a, int imm);
__m128i _mm_srli_epi16(__m128i a, int imm);
int _mm_cvtsi128_si32(__m128i a);
int _mm_extract_epi16(__m128i a, int imm);
// Copyright 2022 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
inline __attribute__((__always_inline__)) static uint16_t unaligned_load_s16(const void* address) {
  typedef __attribute__((__aligned__(1))) int16_t xnn_unaligned_int16_t;
  return *((const xnn_unaligned_int16_t*)address);
}
inline __attribute__((__always_inline__)) static uint16_t unaligned_load_u16(const void* address) {
  typedef __attribute__((__aligned__(1))) uint16_t xnn_unaligned_uint16_t;
  return *((const xnn_unaligned_uint16_t*)address);
}
inline __attribute__((__always_inline__)) static float unaligned_load_f32(const void* address) {
  typedef __attribute__((__aligned__(1))) float xnn_unaligned_float;
  return *((const xnn_unaligned_float*)address);
}
inline __attribute__((__always_inline__)) static int32_t unaligned_load_s32(const void* address) {
  typedef __attribute__((__aligned__(1))) int32_t xnn_unaligned_int32_t;
  return *((const xnn_unaligned_int32_t*)address);
}
inline __attribute__((__always_inline__)) static uint32_t unaligned_load_u32(const void* address) {
  typedef __attribute__((__aligned__(1))) uint32_t xnn_unaligned_uint32_t;
  return *((const xnn_unaligned_uint32_t*)address);
}
inline __attribute__((__always_inline__)) static float unaligned_indexed_load_f32(const void* address,
                                                   size_t index) {
  typedef __attribute__((__aligned__(1))) float xnn_unaligned_float;
  return ((const xnn_unaligned_float*)address)[index];
}
inline __attribute__((__always_inline__)) static uint16_t unaligned_indexed_load_u16(const void* address,
                                                      size_t index) {
  typedef __attribute__((__aligned__(1))) uint16_t xnn_unaligned_uint16_t;
  return ((const xnn_unaligned_uint16_t*)address)[index];
}
inline __attribute__((__always_inline__)) static int32_t unaligned_indexed_load_s32(const void* address,
                                                     size_t index) {
  typedef __attribute__((__aligned__(1))) int32_t xnn_unaligned_int32_t;
  return ((const xnn_unaligned_int32_t*)address)[index];
}
inline __attribute__((__always_inline__)) static uint32_t unaligned_indexed_load_u32(const void* address,
                                                      size_t index) {
  typedef __attribute__((__aligned__(1))) uint32_t xnn_unaligned_uint32_t;
  return ((const xnn_unaligned_uint32_t*)address)[index];
}
inline __attribute__((__always_inline__)) static void unaligned_store_u16(void* address, uint16_t value) {
  typedef __attribute__((__aligned__(1))) uint16_t xnn_unaligned_uint16_t;
  *((xnn_unaligned_uint16_t*)address) = value;
}
inline __attribute__((__always_inline__)) static void unaligned_store_f32(void* address, float value) {
  typedef __attribute__((__aligned__(1))) float xnn_unaligned_float;
  *((xnn_unaligned_float*)address) = value;
}
inline __attribute__((__always_inline__)) static void unaligned_store_s32(void* address, int32_t value) {
  typedef __attribute__((__aligned__(1))) int32_t xnn_unaligned_int32_t;
  *((xnn_unaligned_int32_t*)address) = value;
}
inline __attribute__((__always_inline__)) static void unaligned_store_u32(void* address, uint32_t value) {
  typedef __attribute__((__aligned__(1))) uint32_t xnn_unaligned_uint32_t;
  *((xnn_unaligned_uint32_t*)address) = value;
}
inline __attribute__((__always_inline__)) static void unaligned_indexed_store_f32(void* address, size_t index,
                                                   float value) {
  typedef __attribute__((__aligned__(1))) float xnn_unaligned_float;
  ((xnn_unaligned_float*)address)[index] = value;
}
inline __attribute__((__always_inline__)) static void unaligned_indexed_store_s32(void* address, size_t index,
                                                   int32_t value) {
  typedef __attribute__((__aligned__(1))) int32_t xnn_unaligned_int32_t;
  ((xnn_unaligned_int32_t*)address)[index] = value;
}
inline __attribute__((__always_inline__)) static void unaligned_indexed_store_u32(void* address, size_t index,
                                                   uint32_t value) {
  typedef __attribute__((__aligned__(1))) uint32_t xnn_unaligned_uint32_t;
  ((xnn_unaligned_uint32_t*)address)[index] = value;
}
inline __attribute__((__always_inline__)) static void unaligned_indexed_store_u16(void* address, size_t index,
                                                   uint16_t value) {
  typedef __attribute__((__aligned__(1))) uint16_t xnn_unaligned_uint16_t;
  ((xnn_unaligned_uint16_t*)address)[index] = value;
}
inline __attribute__((__always_inline__)) static uint64_t unaligned_load_u64(const void* address) {
  typedef __attribute__((__aligned__(1))) uint64_t xnn_unaligned_uint64_t;
  return *((const xnn_unaligned_uint64_t*)address);
}
// SIMD vector type for s8 using SSE41.
typedef __m128i xnn_simd_s8_t;
// Arithmetic operations.
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_add_s8(xnn_simd_s8_t a, xnn_simd_s8_t b) {
  return _mm_add_epi8(a, b);
}
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_max_s8(xnn_simd_s8_t a, xnn_simd_s8_t b) {
  return _mm_max_epi8(a, b);
}
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_min_s8(xnn_simd_s8_t a, xnn_simd_s8_t b) {
  return _mm_min_epi8(a, b);
}
static inline __attribute__((__always_inline__)) int8_t xnn_reduce_max_s8(xnn_simd_s8_t a) {
  xnn_simd_s8_t vmax = _mm_max_epi8(a, _mm_unpackhi_epi64(a, a));
  vmax = _mm_max_epi8(vmax, _mm_srli_epi64(vmax, 32));
  vmax = _mm_max_epi8(vmax, _mm_srli_epi32(vmax, 16));
  vmax = _mm_max_epi8(vmax, _mm_srli_epi16(vmax, 8));
  return (int8_t)_mm_cvtsi128_si32(vmax);
}
static inline __attribute__((__always_inline__)) int8_t xnn_reduce_min_s8(xnn_simd_s8_t a) {
  xnn_simd_s8_t vmin = _mm_min_epi8(a, _mm_unpackhi_epi64(a, a));
  vmin = _mm_min_epi8(vmin, _mm_srli_epi64(vmin, 32));
  vmin = _mm_min_epi8(vmin, _mm_srli_epi32(vmin, 16));
  vmin = _mm_min_epi8(vmin, _mm_srli_epi16(vmin, 8));
  return (int8_t)_mm_cvtsi128_si32(vmin);
}
// Load/store operations.
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_loadu_s8(const int8_t* ptr) {
  return _mm_loadu_si128((const __m128i*)ptr);
}
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_load_s8(const int8_t* ptr) {
  return _mm_load_si128((const __m128i*)ptr);
}
static inline __attribute__((__always_inline__)) void xnn_storeu_s8(int8_t* ptr, xnn_simd_s8_t v) {
  _mm_storeu_si128((__m128i*)ptr, v);
}
static inline __attribute__((__always_inline__)) void xnn_store_s8(int8_t* ptr, xnn_simd_s8_t v) {
  _mm_store_si128((__m128i*)ptr, v);
}
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_set1_s8(int8_t v) {
  return _mm_set1_epi8(v);
}
// Tail load/store operations.
static inline __attribute__((__always_inline__)) xnn_simd_s8_t
xnn_load_tail_s8(const int8_t* input, size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 16);
  return _mm_loadu_si128((const __m128i*)input);
}
static inline __attribute__((__always_inline__)) xnn_simd_s8_t xnn_load_tail_safe_s8(const int8_t* input,
                                                      size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 16);
  __attribute__((__aligned__(16))) int8_t padded[16];
  int8_t* d = &padded[0];
  switch (num_elements) {
    case 15:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 14:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 13:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 12:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 11:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 10:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 9:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 8:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 7:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 6:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 5:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 4:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 3:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 2:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 1:
      *d++ = *input++;
      __attribute__((fallthrough));
    default:
      break;
  }
  return _mm_load_si128((const __m128i*)&padded[0]);
}
static inline __attribute__((__always_inline__)) void xnn_store_tail_s8(int8_t* output, xnn_simd_s8_t v,
                                         size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 16);
  if (num_elements & 8) {
    _mm_storel_epi64((__m128i*)output, v);
    output += 8;
    v = _mm_unpackhi_epi64(v, v);
  }
  if (num_elements & 4) {
    unaligned_store_u32(output, (uint32_t)_mm_cvtsi128_si32(v));
    output += 4;
    v = _mm_srli_epi64(v, 32);
  }
  if (num_elements & 2) {
    unaligned_store_u16(output, (uint16_t)_mm_cvtsi128_si32(v));
    output += 2;
    v = _mm_srli_epi32(v, 16);
  }
  if (num_elements & 1) {
    *output = (uint8_t)_mm_cvtsi128_si32(v);
  }
}
void xnn_s8_maxpool_minmax_ukernel_9p__sse41_u16(
    size_t output_pixels,
    size_t kernel_elements,
    size_t channels,
    const int8_t** input,
    size_t input_offset,
    size_t input_pixel_stride,
    int8_t* output,
    size_t input_increment,
    size_t output_increment,
    const struct xnn_s8_minmax_params* restrict params)
{
  qcp_assert(output_pixels != 0);
  qcp_assert(channels != 0);
  const xnn_simd_s8_t vmin = xnn_set1_s8(params->scalar.min);
  const xnn_simd_s8_t vmax = xnn_set1_s8(params->scalar.max);
  __asm volatile("" ::"m"(vmin));;
  __asm volatile("" ::"m"(vmax));;
  do {
    const int8_t** i = (const int8_t**) input;
    // First pass: load the inputs, store the max pool in the output.
    const int8_t* i0 = *i++;
    const int8_t* i1 = 1 < kernel_elements ? *i++ : i0;
    const int8_t* i2 = 2 < kernel_elements ? *i++ : i0;
    const int8_t* i3 = 3 < kernel_elements ? *i++ : i0;
    const int8_t* i4 = 4 < kernel_elements ? *i++ : i0;
    const int8_t* i5 = 5 < kernel_elements ? *i++ : i0;
    const int8_t* i6 = 6 < kernel_elements ? *i++ : i0;
    const int8_t* i7 = 7 < kernel_elements ? *i++ : i0;
    const int8_t* i8 = 8 < kernel_elements ? *i++ : i0;
    i0 = (const int8_t*) ((uintptr_t) i0 + input_offset);
    i1 = (const int8_t*) ((uintptr_t) i1 + input_offset);
    i2 = (const int8_t*) ((uintptr_t) i2 + input_offset);
    i3 = (const int8_t*) ((uintptr_t) i3 + input_offset);
    i4 = (const int8_t*) ((uintptr_t) i4 + input_offset);
    i5 = (const int8_t*) ((uintptr_t) i5 + input_offset);
    i6 = (const int8_t*) ((uintptr_t) i6 + input_offset);
    i7 = (const int8_t*) ((uintptr_t) i7 + input_offset);
    i8 = (const int8_t*) ((uintptr_t) i8 + input_offset);
    int8_t* o = (int8_t*) output;
    size_t c = channels;
    for (; c >= 16; c -= 16) {
      const xnn_simd_s8_t vi0 = xnn_loadu_s8(i0); i0 += 16;
      const xnn_simd_s8_t vi1 = xnn_loadu_s8(i1); i1 += 16;
      const xnn_simd_s8_t vi2 = xnn_loadu_s8(i2); i2 += 16;
      const xnn_simd_s8_t vi3 = xnn_loadu_s8(i3); i3 += 16;
      const xnn_simd_s8_t vi4 = xnn_loadu_s8(i4); i4 += 16;
      const xnn_simd_s8_t vi5 = xnn_loadu_s8(i5); i5 += 16;
      const xnn_simd_s8_t vi6 = xnn_loadu_s8(i6); i6 += 16;
      const xnn_simd_s8_t vi7 = xnn_loadu_s8(i7); i7 += 16;
      const xnn_simd_s8_t vi8 = xnn_loadu_s8(i8); i8 += 16;
      const xnn_simd_s8_t vmax018 = xnn_max_s8(xnn_max_s8(vi0, vi1), vi8);
      const xnn_simd_s8_t vmax23 = xnn_max_s8(vi2, vi3);
      const xnn_simd_s8_t vmax45 = xnn_max_s8(vi4, vi5);
      const xnn_simd_s8_t vmax67 = xnn_max_s8(vi6, vi7);
      const xnn_simd_s8_t vmax2345 = xnn_max_s8(vmax23, vmax45);
      const xnn_simd_s8_t vmax01678 = xnn_max_s8(vmax018, vmax67);
      xnn_simd_s8_t vacc = xnn_max_s8(vmax2345, vmax01678);
      vacc = xnn_max_s8(vacc, vmin);
      vacc = xnn_min_s8(vacc, vmax);
      vacc = vacc;
      xnn_storeu_s8(o, vacc); o += 16;
    }
    if (c > 0) {
      const xnn_simd_s8_t vi0 = xnn_load_tail_s8(i0, c);
      const xnn_simd_s8_t vi1 = xnn_load_tail_s8(i1, c);
      const xnn_simd_s8_t vi2 = xnn_load_tail_s8(i2, c);
      const xnn_simd_s8_t vi3 = xnn_load_tail_s8(i3, c);
      const xnn_simd_s8_t vi4 = xnn_load_tail_s8(i4, c);
      const xnn_simd_s8_t vi5 = xnn_load_tail_s8(i5, c);
      const xnn_simd_s8_t vi6 = xnn_load_tail_s8(i6, c);
      const xnn_simd_s8_t vi7 = xnn_load_tail_s8(i7, c);
      const xnn_simd_s8_t vi8 = xnn_load_tail_s8(i8, c);
      const xnn_simd_s8_t vmax018 = xnn_max_s8(xnn_max_s8(vi0, vi1), vi8);
      const xnn_simd_s8_t vmax23 = xnn_max_s8(vi2, vi3);
      const xnn_simd_s8_t vmax45 = xnn_max_s8(vi4, vi5);
      const xnn_simd_s8_t vmax67 = xnn_max_s8(vi6, vi7);
      const xnn_simd_s8_t vmax2345 = xnn_max_s8(vmax23, vmax45);
      const xnn_simd_s8_t vmax01678 = xnn_max_s8(vmax018, vmax67);
      xnn_simd_s8_t vacc = xnn_max_s8(vmax2345, vmax01678);
      vacc = xnn_max_s8(vacc, vmin);
      vacc = xnn_min_s8(vacc, vmax);
      vacc = vacc;
      xnn_store_tail_s8(o, vacc, c); o += c;
    }
    // Passes 1 - n: Max more inputs to the output.
    o = (int8_t*) output;
    for (ptrdiff_t k = (ptrdiff_t) kernel_elements - 9; k > 0; k -= 9) {
      const int8_t* i0 = *i++;
      const int8_t* i1 = 1 < k ? *i++ : i0;
      const int8_t* i2 = 2 < k ? *i++ : i0;
      const int8_t* i3 = 3 < k ? *i++ : i0;
      const int8_t* i4 = 4 < k ? *i++ : i0;
      const int8_t* i5 = 5 < k ? *i++ : i0;
      const int8_t* i6 = 6 < k ? *i++ : i0;
      const int8_t* i7 = 7 < k ? *i++ : i0;
      const int8_t* i8 = 8 < k ? *i++ : i0;
      i0 = (const int8_t*) ((uintptr_t) i0 + input_offset);
      i1 = (const int8_t*) ((uintptr_t) i1 + input_offset);
      i2 = (const int8_t*) ((uintptr_t) i2 + input_offset);
      i3 = (const int8_t*) ((uintptr_t) i3 + input_offset);
      i4 = (const int8_t*) ((uintptr_t) i4 + input_offset);
      i5 = (const int8_t*) ((uintptr_t) i5 + input_offset);
      i6 = (const int8_t*) ((uintptr_t) i6 + input_offset);
      i7 = (const int8_t*) ((uintptr_t) i7 + input_offset);
      i8 = (const int8_t*) ((uintptr_t) i8 + input_offset);
      int8_t* o = (int8_t*) output;
      size_t c = channels;
      for (; c >= 16; c -= 16) {
        const xnn_simd_s8_t vi0 = xnn_loadu_s8(i0); i0 += 16;
        const xnn_simd_s8_t vi1 = xnn_loadu_s8(i1); i1 += 16;
        const xnn_simd_s8_t vi2 = xnn_loadu_s8(i2); i2 += 16;
        const xnn_simd_s8_t vi3 = xnn_loadu_s8(i3); i3 += 16;
        const xnn_simd_s8_t vi4 = xnn_loadu_s8(i4); i4 += 16;
        const xnn_simd_s8_t vi5 = xnn_loadu_s8(i5); i5 += 16;
        const xnn_simd_s8_t vi6 = xnn_loadu_s8(i6); i6 += 16;
        const xnn_simd_s8_t vi7 = xnn_loadu_s8(i7); i7 += 16;
        const xnn_simd_s8_t vi8 = xnn_loadu_s8(i8); i8 += 16;
        const xnn_simd_s8_t vprev = xnn_loadu_s8(o);
        const xnn_simd_s8_t vmax018 = xnn_max_s8(xnn_max_s8(vi0, vi1), vi8);
        const xnn_simd_s8_t vmax23 = xnn_max_s8(vi2, vi3);
        const xnn_simd_s8_t vmax45 = xnn_max_s8(vi4, vi5);
        const xnn_simd_s8_t vmax67 = xnn_max_s8(vi6, vi7);
        const xnn_simd_s8_t vmax2345 = xnn_max_s8(vmax23, vmax45);
        const xnn_simd_s8_t vmax01678 = xnn_max_s8(vmax018, vmax67);
        const xnn_simd_s8_t vmax012345678 = xnn_max_s8(vmax2345, vmax01678);
        xnn_simd_s8_t vacc = xnn_max_s8(vprev, vmax012345678);
        vacc = xnn_min_s8(vacc, vmax);
        vacc = vacc;
        xnn_storeu_s8(o, vacc); o += 16;
      }
      if (c > 0) {
        const xnn_simd_s8_t vi0 = xnn_load_tail_s8(i0, c);
        const xnn_simd_s8_t vi1 = xnn_load_tail_s8(i1, c);
        const xnn_simd_s8_t vi2 = xnn_load_tail_s8(i2, c);
        const xnn_simd_s8_t vi3 = xnn_load_tail_s8(i3, c);
        const xnn_simd_s8_t vi4 = xnn_load_tail_s8(i4, c);
        const xnn_simd_s8_t vi5 = xnn_load_tail_s8(i5, c);
        const xnn_simd_s8_t vi6 = xnn_load_tail_s8(i6, c);
        const xnn_simd_s8_t vi7 = xnn_load_tail_s8(i7, c);
        const xnn_simd_s8_t vi8 = xnn_load_tail_s8(i8, c);
        const xnn_simd_s8_t vprev = xnn_load_tail_safe_s8(o, c);
        const xnn_simd_s8_t vmax018 = xnn_max_s8(xnn_max_s8(vi0, vi1), vi8);
        const xnn_simd_s8_t vmax23 = xnn_max_s8(vi2, vi3);
        const xnn_simd_s8_t vmax45 = xnn_max_s8(vi4, vi5);
        const xnn_simd_s8_t vmax67 = xnn_max_s8(vi6, vi7);
        const xnn_simd_s8_t vmax2345 = xnn_max_s8(vmax23, vmax45);
        const xnn_simd_s8_t vmax01678 = xnn_max_s8(vmax018, vmax67);
        const xnn_simd_s8_t vmax012345678 = xnn_max_s8(vmax2345, vmax01678);
        xnn_simd_s8_t vacc = xnn_max_s8(vprev, vmax012345678);
        vacc = xnn_min_s8(vacc, vmax);
        vacc = vacc;
        xnn_store_tail_s8(o, vacc, c);
      }
    }
    input = (const int8_t**) ((uintptr_t) input + input_increment);
    input_offset += input_pixel_stride;
    output = (int8_t*) ((uintptr_t) output + output_increment);
  } while (--output_pixels != 0);
}
