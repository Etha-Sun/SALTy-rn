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


















// Copyright 2022 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.









inline static void unaligned_store_u16(void* address, uint16_t value) {
  typedef __attribute__((__aligned__(1))) uint16_t xnn_unaligned_uint16_t;
  *((xnn_unaligned_uint16_t*)address) = value;
}


inline static void unaligned_store_u32(void* address, uint32_t value) {
  typedef __attribute__((__aligned__(1))) uint32_t xnn_unaligned_uint32_t;
  *((xnn_unaligned_uint32_t*)address) = value;
}





// SIMD vector type for u8 using SSE41.
typedef __m128i xnn_simd_u8_t;
// Arithmetic operations.

static inline void xnn_max_u8(xnn_simd_u8_t *qcp_r, const xnn_simd_u8_t *qcpp_a, const xnn_simd_u8_t *qcpp_b) {
  {
    qcpo__mm_max_epu8(qcp_r, qcpp_a, qcpp_b);
    return;
  }
}
static inline void xnn_min_u8(xnn_simd_u8_t *qcp_r, const xnn_simd_u8_t *qcpp_a, const xnn_simd_u8_t *qcpp_b) {
  {
    qcpo__mm_min_epu8(qcp_r, qcpp_a, qcpp_b);
    return;
  }
}



// Load/store operations.
static inline void xnn_loadu_u8(xnn_simd_u8_t *qcp_r, const uint8_t* ptr) {
  {
    qcpo__mm_loadu_si128(qcp_r, (const __m128i*)ptr);
    return;
  }
}

static inline void xnn_storeu_u8(uint8_t* ptr, const xnn_simd_u8_t *qcpp_v) {
  qcpo__mm_storeu_si128((__m128i*)ptr, qcpp_v);
}

static inline void xnn_set1_u8(xnn_simd_u8_t *qcp_r, uint8_t v) {
  {
    qcpo__mm_set1_epi8(qcp_r, v);
    return;
  }
}
// Tail load/store operations.
static inline void
xnn_load_tail_u8(xnn_simd_u8_t *qcp_r, const uint8_t* input, size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 16);
  {
    qcpo__mm_loadu_si128(qcp_r, (const __m128i*)input);
    return;
  }
}
static inline void xnn_load_tail_safe_u8(xnn_simd_u8_t *qcp_r, const uint8_t* input,
                                                      size_t num_elements) {
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 16);
  /* R64: aligned(16) recorded in alignments.json */ uint8_t padded[16];
  uint8_t* d = &padded[0];
  switch (num_elements) {
    case 15:
      { *d = *input; d += 1; input += 1; }
      ;
    case 14:
      { *d = *input; d += 1; input += 1; }
      ;
    case 13:
      { *d = *input; d += 1; input += 1; }
      ;
    case 12:
      { *d = *input; d += 1; input += 1; }
      ;
    case 11:
      { *d = *input; d += 1; input += 1; }
      ;
    case 10:
      { *d = *input; d += 1; input += 1; }
      ;
    case 9:
      { *d = *input; d += 1; input += 1; }
      ;
    case 8:
      { *d = *input; d += 1; input += 1; }
      ;
    case 7:
      { *d = *input; d += 1; input += 1; }
      ;
    case 6:
      { *d = *input; d += 1; input += 1; }
      ;
    case 5:
      { *d = *input; d += 1; input += 1; }
      ;
    case 4:
      { *d = *input; d += 1; input += 1; }
      ;
    case 3:
      { *d = *input; d += 1; input += 1; }
      ;
    case 2:
      { *d = *input; d += 1; input += 1; }
      ;
    case 1:
      { *d = *input; d += 1; input += 1; }
      ;
    default:
      break;
  }
  {
    qcpo__mm_load_si128(qcp_r, (const __m128i*)&padded[0]);
    return;
  }
}
static inline void xnn_store_tail_u8(uint8_t* output, const xnn_simd_u8_t *qcpp_v,
                                         size_t num_elements) {
                                           xnn_simd_u8_t v;
                                           qcp_copy___m128i(&v, qcpp_v);
  qcp_assert(num_elements > 0);
  qcp_assert(num_elements < 16);
  if (num_elements & (8 * sizeof(uint8_t))) {
    qcpo__mm_storel_epi64((__m128i*)output, &v);
    xnn_simd_u8_t qcpv_dup1;
    qcp_copy___m128i(&qcpv_dup1, &v);
    {
      xnn_simd_u8_t qcpv_t1;
      qcpo__mm_unpackhi_epi64(&qcpv_t1, &v, &qcpv_dup1);
      qcp_copy___m128i(&v, &qcpv_t1);
    }
    output += 8;
  }
  if (num_elements & (4 * sizeof(uint8_t))) {
    const int qcpv_h1 = qcpo__mm_cvtsi128_si32(&v);
    unaligned_store_u32(output, (uint32_t)qcpv_h1);
    {
      xnn_simd_u8_t qcpv_t2;
      qcpo__mm_srli_epi64(&qcpv_t2, &v, 32);
      qcp_copy___m128i(&v, &qcpv_t2);
    }
    output += 4;
  }
  if (num_elements & (2 * sizeof(uint8_t))) {
    const int qcpv_h2 = qcpo__mm_extract_epi16(&v, 0);
    unaligned_store_u16(output, (uint16_t)qcpv_h2);
    {
      xnn_simd_u8_t qcpv_t3;
      qcpo__mm_srli_epi32(&qcpv_t3, &v, 16);
      qcp_copy___m128i(&v, &qcpv_t3);
    }
    output += 2;
  }
  if (num_elements & (1 * sizeof(uint8_t))) {
    *output = (uint8_t)qcpo__mm_cvtsi128_si32(&v);
  }
}
void xnn_u8_maxpool_minmax_ukernel_9p__sse2_u16(
    size_t output_pixels,
    size_t kernel_elements,
    size_t channels,
    const uint8_t** input,
    size_t input_offset,
    size_t input_pixel_stride,
    uint8_t* output,
    size_t input_increment,
    size_t output_increment,
    const struct xnn_u8_minmax_params* restrict params)
{
  qcp_assert(output_pixels != 0);
  qcp_assert(channels != 0);
  xnn_simd_u8_t vmin;
  xnn_set1_u8(&vmin, params->scalar.min);
  xnn_simd_u8_t vmax;
  xnn_set1_u8(&vmax, params->scalar.max);
  /* R27: empty asm removed */;;
  /* R27: empty asm removed */;;
  do {
    const uint8_t** i = (const uint8_t**) input;
    // First pass: load the inputs, store the max pool in the output.
    const uint8_t* i0 = *i; i += 1;
    const uint8_t* i1;
    if (1 < kernel_elements) { i1 = *i; i += 1; } else { i1 = i0; }
    const uint8_t* i2;
    if (2 < kernel_elements) { i2 = *i; i += 1; } else { i2 = i0; }
    const uint8_t* i3;
    if (3 < kernel_elements) { i3 = *i; i += 1; } else { i3 = i0; }
    const uint8_t* i4;
    if (4 < kernel_elements) { i4 = *i; i += 1; } else { i4 = i0; }
    const uint8_t* i5;
    if (5 < kernel_elements) { i5 = *i; i += 1; } else { i5 = i0; }
    const uint8_t* i6;
    if (6 < kernel_elements) { i6 = *i; i += 1; } else { i6 = i0; }
    const uint8_t* i7;
    if (7 < kernel_elements) { i7 = *i; i += 1; } else { i7 = i0; }
    const uint8_t* i8;
    if (8 < kernel_elements) { i8 = *i; i += 1; } else { i8 = i0; }
    i0 = (const uint8_t*) ((uintptr_t) i0 + input_offset);
    i1 = (const uint8_t*) ((uintptr_t) i1 + input_offset);
    i2 = (const uint8_t*) ((uintptr_t) i2 + input_offset);
    i3 = (const uint8_t*) ((uintptr_t) i3 + input_offset);
    i4 = (const uint8_t*) ((uintptr_t) i4 + input_offset);
    i5 = (const uint8_t*) ((uintptr_t) i5 + input_offset);
    i6 = (const uint8_t*) ((uintptr_t) i6 + input_offset);
    i7 = (const uint8_t*) ((uintptr_t) i7 + input_offset);
    i8 = (const uint8_t*) ((uintptr_t) i8 + input_offset);
    uint8_t* o = (uint8_t*) output;
    size_t c = channels;
    for (; c >= 16; c -= 16) {
      xnn_simd_u8_t vi0;
      xnn_loadu_u8(&vi0, i0); i0 += 16;
      xnn_simd_u8_t vi1;
      xnn_loadu_u8(&vi1, i1); i1 += 16;
      xnn_simd_u8_t vi2;
      xnn_loadu_u8(&vi2, i2); i2 += 16;
      xnn_simd_u8_t vi3;
      xnn_loadu_u8(&vi3, i3); i3 += 16;
      xnn_simd_u8_t vi4;
      xnn_loadu_u8(&vi4, i4); i4 += 16;
      xnn_simd_u8_t vi5;
      xnn_loadu_u8(&vi5, i5); i5 += 16;
      xnn_simd_u8_t vi6;
      xnn_loadu_u8(&vi6, i6); i6 += 16;
      xnn_simd_u8_t vi7;
      xnn_loadu_u8(&vi7, i7); i7 += 16;
      xnn_simd_u8_t vi8;
      xnn_loadu_u8(&vi8, i8); i8 += 16;
      xnn_simd_u8_t qcpv_h3;
      xnn_max_u8(&qcpv_h3, &vi0, &vi1);
      xnn_simd_u8_t vmax018;
      xnn_max_u8(&vmax018, &qcpv_h3, &vi8);
      xnn_simd_u8_t vmax23;
      xnn_max_u8(&vmax23, &vi2, &vi3);
      xnn_simd_u8_t vmax45;
      xnn_max_u8(&vmax45, &vi4, &vi5);
      xnn_simd_u8_t vmax67;
      xnn_max_u8(&vmax67, &vi6, &vi7);
      xnn_simd_u8_t vmax2345;
      xnn_max_u8(&vmax2345, &vmax23, &vmax45);
      xnn_simd_u8_t vmax01678;
      xnn_max_u8(&vmax01678, &vmax018, &vmax67);
      xnn_simd_u8_t vacc;
      xnn_max_u8(&vacc, &vmax2345, &vmax01678);
      {
        xnn_simd_u8_t qcpv_t4;
        xnn_max_u8(&qcpv_t4, &vacc, &vmin);
        qcp_copy___m128i(&vacc, &qcpv_t4);
      }
      {
        xnn_simd_u8_t qcpv_t5;
        xnn_min_u8(&qcpv_t5, &vacc, &vmax);
        qcp_copy___m128i(&vacc, &qcpv_t5);
      }
      ; /* R61 removed: vacc = vacc; */
      xnn_storeu_u8(o, &vacc); o += 16;
    }
    if (c > 0) {
      xnn_simd_u8_t vi0;
      xnn_load_tail_u8(&vi0, i0, c);
      xnn_simd_u8_t vi1;
      xnn_load_tail_u8(&vi1, i1, c);
      xnn_simd_u8_t vi2;
      xnn_load_tail_u8(&vi2, i2, c);
      xnn_simd_u8_t vi3;
      xnn_load_tail_u8(&vi3, i3, c);
      xnn_simd_u8_t vi4;
      xnn_load_tail_u8(&vi4, i4, c);
      xnn_simd_u8_t vi5;
      xnn_load_tail_u8(&vi5, i5, c);
      xnn_simd_u8_t vi6;
      xnn_load_tail_u8(&vi6, i6, c);
      xnn_simd_u8_t vi7;
      xnn_load_tail_u8(&vi7, i7, c);
      xnn_simd_u8_t vi8;
      xnn_load_tail_u8(&vi8, i8, c);
      xnn_simd_u8_t qcpv_h4;
      xnn_max_u8(&qcpv_h4, &vi0, &vi1);
      xnn_simd_u8_t vmax018;
      xnn_max_u8(&vmax018, &qcpv_h4, &vi8);
      xnn_simd_u8_t vmax23;
      xnn_max_u8(&vmax23, &vi2, &vi3);
      xnn_simd_u8_t vmax45;
      xnn_max_u8(&vmax45, &vi4, &vi5);
      xnn_simd_u8_t vmax67;
      xnn_max_u8(&vmax67, &vi6, &vi7);
      xnn_simd_u8_t vmax2345;
      xnn_max_u8(&vmax2345, &vmax23, &vmax45);
      xnn_simd_u8_t vmax01678;
      xnn_max_u8(&vmax01678, &vmax018, &vmax67);
      xnn_simd_u8_t vacc;
      xnn_max_u8(&vacc, &vmax2345, &vmax01678);
      {
        xnn_simd_u8_t qcpv_t6;
        xnn_max_u8(&qcpv_t6, &vacc, &vmin);
        qcp_copy___m128i(&vacc, &qcpv_t6);
      }
      {
        xnn_simd_u8_t qcpv_t7;
        xnn_min_u8(&qcpv_t7, &vacc, &vmax);
        qcp_copy___m128i(&vacc, &qcpv_t7);
      }
      ; /* R61 removed: vacc = vacc; */
      xnn_store_tail_u8(o, &vacc, c); o += c;
    }
    // Passes 1 - n: Max more inputs to the output.
    o = (uint8_t*) output;
    for (ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9; k > 0; k -= 9) {
      const uint8_t* i0__s4 = *i; i += 1;
      const uint8_t* i1__s4;
      if (1 < k) { i1__s4 = *i; i += 1; } else { i1__s4 = i0__s4; }
      const uint8_t* i2__s4;
      if (2 < k) { i2__s4 = *i; i += 1; } else { i2__s4 = i0__s4; }
      const uint8_t* i3__s4;
      if (3 < k) { i3__s4 = *i; i += 1; } else { i3__s4 = i0__s4; }
      const uint8_t* i4__s4;
      if (4 < k) { i4__s4 = *i; i += 1; } else { i4__s4 = i0__s4; }
      const uint8_t* i5__s4;
      if (5 < k) { i5__s4 = *i; i += 1; } else { i5__s4 = i0__s4; }
      const uint8_t* i6__s4;
      if (6 < k) { i6__s4 = *i; i += 1; } else { i6__s4 = i0__s4; }
      const uint8_t* i7__s4;
      if (7 < k) { i7__s4 = *i; i += 1; } else { i7__s4 = i0__s4; }
      const uint8_t* i8__s4;
      if (8 < k) { i8__s4 = *i; i += 1; } else { i8__s4 = i0__s4; }
      i0__s4 = (const uint8_t*) ((uintptr_t) i0__s4 + input_offset);
      i1__s4 = (const uint8_t*) ((uintptr_t) i1__s4 + input_offset);
      i2__s4 = (const uint8_t*) ((uintptr_t) i2__s4 + input_offset);
      i3__s4 = (const uint8_t*) ((uintptr_t) i3__s4 + input_offset);
      i4__s4 = (const uint8_t*) ((uintptr_t) i4__s4 + input_offset);
      i5__s4 = (const uint8_t*) ((uintptr_t) i5__s4 + input_offset);
      i6__s4 = (const uint8_t*) ((uintptr_t) i6__s4 + input_offset);
      i7__s4 = (const uint8_t*) ((uintptr_t) i7__s4 + input_offset);
      i8__s4 = (const uint8_t*) ((uintptr_t) i8__s4 + input_offset);
      uint8_t* o__s4 = (uint8_t*) output;
      size_t c__s4 = channels;
      for (; c__s4 >= 16; c__s4 -= 16) {
        xnn_simd_u8_t vi0;
        xnn_loadu_u8(&vi0, i0__s4); i0__s4 += 16;
        xnn_simd_u8_t vi1;
        xnn_loadu_u8(&vi1, i1__s4); i1__s4 += 16;
        xnn_simd_u8_t vi2;
        xnn_loadu_u8(&vi2, i2__s4); i2__s4 += 16;
        xnn_simd_u8_t vi3;
        xnn_loadu_u8(&vi3, i3__s4); i3__s4 += 16;
        xnn_simd_u8_t vi4;
        xnn_loadu_u8(&vi4, i4__s4); i4__s4 += 16;
        xnn_simd_u8_t vi5;
        xnn_loadu_u8(&vi5, i5__s4); i5__s4 += 16;
        xnn_simd_u8_t vi6;
        xnn_loadu_u8(&vi6, i6__s4); i6__s4 += 16;
        xnn_simd_u8_t vi7;
        xnn_loadu_u8(&vi7, i7__s4); i7__s4 += 16;
        xnn_simd_u8_t vi8;
        xnn_loadu_u8(&vi8, i8__s4); i8__s4 += 16;
        xnn_simd_u8_t vprev;
        xnn_loadu_u8(&vprev, o__s4);
        xnn_simd_u8_t qcpv_h5;
        xnn_max_u8(&qcpv_h5, &vi0, &vi1);
        xnn_simd_u8_t vmax018;
        xnn_max_u8(&vmax018, &qcpv_h5, &vi8);
        xnn_simd_u8_t vmax23;
        xnn_max_u8(&vmax23, &vi2, &vi3);
        xnn_simd_u8_t vmax45;
        xnn_max_u8(&vmax45, &vi4, &vi5);
        xnn_simd_u8_t vmax67;
        xnn_max_u8(&vmax67, &vi6, &vi7);
        xnn_simd_u8_t vmax2345;
        xnn_max_u8(&vmax2345, &vmax23, &vmax45);
        xnn_simd_u8_t vmax01678;
        xnn_max_u8(&vmax01678, &vmax018, &vmax67);
        xnn_simd_u8_t vmax012345678;
        xnn_max_u8(&vmax012345678, &vmax2345, &vmax01678);
        xnn_simd_u8_t vacc;
        xnn_max_u8(&vacc, &vprev, &vmax012345678);
        {
          xnn_simd_u8_t qcpv_t8;
          xnn_min_u8(&qcpv_t8, &vacc, &vmax);
          qcp_copy___m128i(&vacc, &qcpv_t8);
        }
        ; /* R61 removed: vacc = vacc; */
        xnn_storeu_u8(o__s4, &vacc); o__s4 += 16;
      }
      if (c__s4 > 0) {
        xnn_simd_u8_t vi0;
        xnn_load_tail_u8(&vi0, i0__s4, c__s4);
        xnn_simd_u8_t vi1;
        xnn_load_tail_u8(&vi1, i1__s4, c__s4);
        xnn_simd_u8_t vi2;
        xnn_load_tail_u8(&vi2, i2__s4, c__s4);
        xnn_simd_u8_t vi3;
        xnn_load_tail_u8(&vi3, i3__s4, c__s4);
        xnn_simd_u8_t vi4;
        xnn_load_tail_u8(&vi4, i4__s4, c__s4);
        xnn_simd_u8_t vi5;
        xnn_load_tail_u8(&vi5, i5__s4, c__s4);
        xnn_simd_u8_t vi6;
        xnn_load_tail_u8(&vi6, i6__s4, c__s4);
        xnn_simd_u8_t vi7;
        xnn_load_tail_u8(&vi7, i7__s4, c__s4);
        xnn_simd_u8_t vi8;
        xnn_load_tail_u8(&vi8, i8__s4, c__s4);
        xnn_simd_u8_t vprev;
        xnn_load_tail_safe_u8(&vprev, o__s4, c__s4);
        xnn_simd_u8_t qcpv_h6;
        xnn_max_u8(&qcpv_h6, &vi0, &vi1);
        xnn_simd_u8_t vmax018;
        xnn_max_u8(&vmax018, &qcpv_h6, &vi8);
        xnn_simd_u8_t vmax23;
        xnn_max_u8(&vmax23, &vi2, &vi3);
        xnn_simd_u8_t vmax45;
        xnn_max_u8(&vmax45, &vi4, &vi5);
        xnn_simd_u8_t vmax67;
        xnn_max_u8(&vmax67, &vi6, &vi7);
        xnn_simd_u8_t vmax2345;
        xnn_max_u8(&vmax2345, &vmax23, &vmax45);
        xnn_simd_u8_t vmax01678;
        xnn_max_u8(&vmax01678, &vmax018, &vmax67);
        xnn_simd_u8_t vmax012345678;
        xnn_max_u8(&vmax012345678, &vmax2345, &vmax01678);
        xnn_simd_u8_t vacc;
        xnn_max_u8(&vacc, &vprev, &vmax012345678);
        {
          xnn_simd_u8_t qcpv_t9;
          xnn_min_u8(&qcpv_t9, &vacc, &vmax);
          qcp_copy___m128i(&vacc, &qcpv_t9);
        }
        ; /* R61 removed: vacc = vacc; */
        xnn_store_tail_u8(o__s4, &vacc, c__s4);
      }
    }
    input = (const uint8_t**) ((uintptr_t) input + input_increment);
    input_offset += input_pixel_stride;
    output = (uint8_t*) ((uintptr_t) output + output_increment);
    output_pixels -= 1;  /* R15: moved from the do-while condition */
  } while (output_pixels != 0);
}
