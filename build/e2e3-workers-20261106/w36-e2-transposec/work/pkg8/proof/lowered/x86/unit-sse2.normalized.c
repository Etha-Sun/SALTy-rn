// clang-format off
// Auto-generated file. Do not edit!
//   Template: src/x32-transposec/sse2.c.in
//   Generator: tools/xngen
//
// Copyright 2021 Google LLC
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
/* Vekto C shim for the SSE2 intrinsics used by XNNPACK x8-transposec-16x16-reuse-mov-sse2 (declarations only;
   the contracts are in the shared contract library). */
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef __m128i __m128i_u;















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
/* Declarations only; the contracts are in the shared common contract library (VEKTO_COMMON_BYTES_UCHAR). */
void unaligned_store_u16(void* address, uint16_t value);
void unaligned_store_u32(void* address, uint32_t value);
void xnn_x8_transposec_ukernel__16x16_reuse_mov_sse2(
    const uint8_t* input,
    uint8_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
{
  ((void) 0);
  ((void) 0);
  const size_t tile_height = 16;
  const size_t tile_width = 16;
  const size_t tile_hbytes = tile_height * sizeof(uint8_t);
  const size_t tile_wbytes = tile_width * sizeof(uint8_t);
  const size_t input_reset = tile_wbytes - round_down_po2(block_height, tile_height) * input_stride;
  const size_t output_reset = tile_width * output_stride - round_down_po2(block_height, 2) * sizeof(uint8_t) - tile_hbytes;
  const uint8_t* i0 = input;
  uint8_t* o = (uint8_t*) ((uintptr_t) output - tile_hbytes);
  const size_t minus_output_stride = -output_stride;
  while (1) {
    const size_t rem = min(block_width - 1, 15);
    const size_t oN_stride = rem * output_stride;
    const size_t oN_offset = oN_stride + tile_hbytes;
    size_t bh = block_height;
    for (; bh >= 16; bh -= 16) {
      __m128i v4_0;
      qcpo__mm_loadu_si128(&v4_0, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_1;
      qcpo__mm_loadu_si128(&v4_1, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_2;
      qcpo__mm_loadu_si128(&v4_2, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_3;
      qcpo__mm_loadu_si128(&v4_3, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_4;
      qcpo__mm_loadu_si128(&v4_4, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_5;
      qcpo__mm_loadu_si128(&v4_5, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_6;
      qcpo__mm_loadu_si128(&v4_6, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_7;
      qcpo__mm_loadu_si128(&v4_7, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_8;
      qcpo__mm_loadu_si128(&v4_8, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_9;
      qcpo__mm_loadu_si128(&v4_9, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_10;
      qcpo__mm_loadu_si128(&v4_10, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_11;
      qcpo__mm_loadu_si128(&v4_11, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_12;
      qcpo__mm_loadu_si128(&v4_12, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_13;
      qcpo__mm_loadu_si128(&v4_13, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_14;
      qcpo__mm_loadu_si128(&v4_14, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v4_15;
      qcpo__mm_loadu_si128(&v4_15, (const __m128i*) i0);
      i0 = (uint8_t*) ((uintptr_t) i0 + input_stride);
      __m128i v3_0;
      qcpo__mm_unpacklo_epi8(&v3_0, &v4_0, &v4_1);
      __m128i v3_1;
      qcpo__mm_unpackhi_epi8(&v3_1, &v4_0, &v4_1);
      __m128i v3_2;
      qcpo__mm_unpacklo_epi8(&v3_2, &v4_2, &v4_3);
      __m128i v3_3;
      qcpo__mm_unpackhi_epi8(&v3_3, &v4_2, &v4_3);
      __m128i v3_4;
      qcpo__mm_unpacklo_epi8(&v3_4, &v4_4, &v4_5);
      __m128i v3_5;
      qcpo__mm_unpackhi_epi8(&v3_5, &v4_4, &v4_5);
      __m128i v3_6;
      qcpo__mm_unpacklo_epi8(&v3_6, &v4_6, &v4_7);
      __m128i v3_7;
      qcpo__mm_unpackhi_epi8(&v3_7, &v4_6, &v4_7);
      __m128i v3_8;
      qcpo__mm_unpacklo_epi8(&v3_8, &v4_8, &v4_9);
      __m128i v3_9;
      qcpo__mm_unpackhi_epi8(&v3_9, &v4_8, &v4_9);
      __m128i v3_10;
      qcpo__mm_unpacklo_epi8(&v3_10, &v4_10, &v4_11);
      __m128i v3_11;
      qcpo__mm_unpackhi_epi8(&v3_11, &v4_10, &v4_11);
      __m128i v3_12;
      qcpo__mm_unpacklo_epi8(&v3_12, &v4_12, &v4_13);
      __m128i v3_13;
      qcpo__mm_unpackhi_epi8(&v3_13, &v4_12, &v4_13);
      __m128i v3_14;
      qcpo__mm_unpacklo_epi8(&v3_14, &v4_14, &v4_15);
      __m128i v3_15;
      qcpo__mm_unpackhi_epi8(&v3_15, &v4_14, &v4_15);
      __m128i v2_0;
      qcpo__mm_unpacklo_epi16(&v2_0, &v3_0, &v3_2);
      __m128i v2_1;
      qcpo__mm_unpackhi_epi16(&v2_1, &v3_0, &v3_2);
      __m128i v2_2;
      qcpo__mm_unpacklo_epi16(&v2_2, &v3_1, &v3_3);
      __m128i v2_3;
      qcpo__mm_unpackhi_epi16(&v2_3, &v3_1, &v3_3);
      __m128i v2_4;
      qcpo__mm_unpacklo_epi16(&v2_4, &v3_4, &v3_6);
      __m128i v2_5;
      qcpo__mm_unpackhi_epi16(&v2_5, &v3_4, &v3_6);
      __m128i v2_6;
      qcpo__mm_unpacklo_epi16(&v2_6, &v3_5, &v3_7);
      __m128i v2_7;
      qcpo__mm_unpackhi_epi16(&v2_7, &v3_5, &v3_7);
      __m128i v2_8;
      qcpo__mm_unpacklo_epi16(&v2_8, &v3_8, &v3_10);
      __m128i v2_9;
      qcpo__mm_unpackhi_epi16(&v2_9, &v3_8, &v3_10);
      __m128i v2_10;
      qcpo__mm_unpacklo_epi16(&v2_10, &v3_9, &v3_11);
      __m128i v2_11;
      qcpo__mm_unpackhi_epi16(&v2_11, &v3_9, &v3_11);
      __m128i v2_12;
      qcpo__mm_unpacklo_epi16(&v2_12, &v3_12, &v3_14);
      __m128i v2_13;
      qcpo__mm_unpackhi_epi16(&v2_13, &v3_12, &v3_14);
      __m128i v2_14;
      qcpo__mm_unpacklo_epi16(&v2_14, &v3_13, &v3_15);
      __m128i v2_15;
      qcpo__mm_unpackhi_epi16(&v2_15, &v3_13, &v3_15);
      __m128i v1_0;
      qcpo__mm_unpacklo_epi32(&v1_0, &v2_0, &v2_4);
      __m128i v1_1;
      qcpo__mm_unpackhi_epi32(&v1_1, &v2_0, &v2_4);
      __m128i v1_2;
      qcpo__mm_unpacklo_epi32(&v1_2, &v2_1, &v2_5);
      __m128i v1_3;
      qcpo__mm_unpackhi_epi32(&v1_3, &v2_1, &v2_5);
      __m128i v1_4;
      qcpo__mm_unpacklo_epi32(&v1_4, &v2_2, &v2_6);
      __m128i v1_5;
      qcpo__mm_unpackhi_epi32(&v1_5, &v2_2, &v2_6);
      __m128i v1_6;
      qcpo__mm_unpacklo_epi32(&v1_6, &v2_3, &v2_7);
      __m128i v1_7;
      qcpo__mm_unpackhi_epi32(&v1_7, &v2_3, &v2_7);
      __m128i v1_8;
      qcpo__mm_unpacklo_epi32(&v1_8, &v2_8, &v2_12);
      __m128i v1_9;
      qcpo__mm_unpackhi_epi32(&v1_9, &v2_8, &v2_12);
      __m128i v1_10;
      qcpo__mm_unpacklo_epi32(&v1_10, &v2_9, &v2_13);
      __m128i v1_11;
      qcpo__mm_unpackhi_epi32(&v1_11, &v2_9, &v2_13);
      __m128i v1_12;
      qcpo__mm_unpacklo_epi32(&v1_12, &v2_10, &v2_14);
      __m128i v1_13;
      qcpo__mm_unpackhi_epi32(&v1_13, &v2_10, &v2_14);
      __m128i v1_14;
      qcpo__mm_unpacklo_epi32(&v1_14, &v2_11, &v2_15);
      __m128i v1_15;
      qcpo__mm_unpackhi_epi32(&v1_15, &v2_11, &v2_15);
      __m128i v0_0;
      qcpo__mm_unpacklo_epi64(&v0_0, &v1_0, &v1_8);
      __m128i v0_1;
      qcpo__mm_unpackhi_epi64(&v0_1, &v1_0, &v1_8);
      __m128i v0_2;
      qcpo__mm_unpacklo_epi64(&v0_2, &v1_1, &v1_9);
      __m128i v0_3;
      qcpo__mm_unpackhi_epi64(&v0_3, &v1_1, &v1_9);
      __m128i v0_4;
      qcpo__mm_unpacklo_epi64(&v0_4, &v1_2, &v1_10);
      __m128i v0_5;
      qcpo__mm_unpackhi_epi64(&v0_5, &v1_2, &v1_10);
      __m128i v0_6;
      qcpo__mm_unpacklo_epi64(&v0_6, &v1_3, &v1_11);
      __m128i v0_7;
      qcpo__mm_unpackhi_epi64(&v0_7, &v1_3, &v1_11);
      __m128i v0_8;
      qcpo__mm_unpacklo_epi64(&v0_8, &v1_4, &v1_12);
      __m128i v0_9;
      qcpo__mm_unpackhi_epi64(&v0_9, &v1_4, &v1_12);
      __m128i v0_10;
      qcpo__mm_unpacklo_epi64(&v0_10, &v1_5, &v1_13);
      __m128i v0_11;
      qcpo__mm_unpackhi_epi64(&v0_11, &v1_5, &v1_13);
      __m128i v0_12;
      qcpo__mm_unpacklo_epi64(&v0_12, &v1_6, &v1_14);
      __m128i v0_13;
      qcpo__mm_unpackhi_epi64(&v0_13, &v1_6, &v1_14);
      __m128i v0_14;
      qcpo__mm_unpacklo_epi64(&v0_14, &v1_7, &v1_15);
      __m128i v0_15;
      qcpo__mm_unpackhi_epi64(&v0_15, &v1_7, &v1_15);
      o = (uint8_t*) ((uintptr_t) o + oN_offset);
      qcpo__mm_storeu_si128((__m128i*) o, &v0_15);
      uint8_t *oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 15)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_14);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 15)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_13);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 13)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_12);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 13)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_11);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 11)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_10);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 11)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_9);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 9)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_8);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 9)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_7);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 7)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_6);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 7)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_5);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 5)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_4);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 5)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_3);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 3)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_2);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width >= 3)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_1);
      oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
      if (!!(block_width > 1)) {
        o = oN;
      }
      qcpo__mm_storeu_si128((__m128i*) o, &v0_0);
    }
    o = (uint8_t*) ((uintptr_t) o + tile_hbytes);
    if (bh != 0) {
      __m128i v4_0;
      qcpo__mm_loadu_si128(&v4_0, (const __m128i*) i0);
      const uint8_t *i1 = (const uint8_t*) ((uintptr_t) i0 + input_stride);
      if (!!(bh < 2)) {
        i1 = i0;
      }
      __m128i v4_1;
      qcpo__mm_loadu_si128(&v4_1, (const __m128i*) i1);
      const uint8_t *i2 = (const uint8_t*) ((uintptr_t) i1 + input_stride);
      if (!!(bh <= 2)) {
        i2 = i1;
      }
      __m128i v4_2;
      qcpo__mm_loadu_si128(&v4_2, (const __m128i*) i2);
      const uint8_t *i3 = (const uint8_t*) ((uintptr_t) i2 + input_stride);
      if (!!(bh < 4)) {
        i3 = i2;
      }
      __m128i v4_3;
      qcpo__mm_loadu_si128(&v4_3, (const __m128i*) i3);
      const uint8_t *i4 = (const uint8_t*) ((uintptr_t) i3 + input_stride);
      if (!!(bh <= 4)) {
        i4 = i3;
      }
      __m128i v4_4;
      qcpo__mm_loadu_si128(&v4_4, (const __m128i*) i4);
      const uint8_t *i5 = (const uint8_t*) ((uintptr_t) i4 + input_stride);
      if (!!(bh < 6)) {
        i5 = i4;
      }
      __m128i v4_5;
      qcpo__mm_loadu_si128(&v4_5, (const __m128i*) i5);
      const uint8_t *i6 = (const uint8_t*) ((uintptr_t) i5 + input_stride);
      if (!!(bh <= 6)) {
        i6 = i5;
      }
      __m128i v4_6;
      qcpo__mm_loadu_si128(&v4_6, (const __m128i*) i6);
      const uint8_t *i7 = (const uint8_t*) ((uintptr_t) i6 + input_stride);
      if (!!(bh < 8)) {
        i7 = i6;
      }
      __m128i v4_7;
      qcpo__mm_loadu_si128(&v4_7, (const __m128i*) i7);
      const uint8_t *i8 = (const uint8_t*) ((uintptr_t) i7 + input_stride);
      if (!!(bh <= 8)) {
        i8 = i7;
      }
      __m128i v4_8;
      qcpo__mm_loadu_si128(&v4_8, (const __m128i*) i8);
      const uint8_t *i9 = (const uint8_t*) ((uintptr_t) i8 + input_stride);
      if (!!(bh < 10)) {
        i9 = i8;
      }
      __m128i v4_9;
      qcpo__mm_loadu_si128(&v4_9, (const __m128i*) i9);
      const uint8_t *i10 = (const uint8_t*) ((uintptr_t) i9 + input_stride);
      if (!!(bh <= 10)) {
        i10 = i9;
      }
      __m128i v4_10;
      qcpo__mm_loadu_si128(&v4_10, (const __m128i*) i10);
      const uint8_t *i11 = (const uint8_t*) ((uintptr_t) i10 + input_stride);
      if (!!(bh < 12)) {
        i11 = i10;
      }
      __m128i v4_11;
      qcpo__mm_loadu_si128(&v4_11, (const __m128i*) i11);
      const uint8_t *i12 = (const uint8_t*) ((uintptr_t) i11 + input_stride);
      if (!!(bh <= 12)) {
        i12 = i11;
      }
      __m128i v4_12;
      qcpo__mm_loadu_si128(&v4_12, (const __m128i*) i12);
      const uint8_t *i13 = (const uint8_t*) ((uintptr_t) i12 + input_stride);
      if (!!(bh < 14)) {
        i13 = i12;
      }
      __m128i v4_13;
      qcpo__mm_loadu_si128(&v4_13, (const __m128i*) i13);
      const uint8_t *i14 = (const uint8_t*) ((uintptr_t) i13 + input_stride);
      if (!!(bh <= 14)) {
        i14 = i13;
      }
      __m128i v4_14;
      qcpo__mm_loadu_si128(&v4_14, (const __m128i*) i14);
      __m128i v4_15;
      qcpo__mm_undefined_si128(&v4_15);
      __m128i v3_0;
      qcpo__mm_unpacklo_epi8(&v3_0, &v4_0, &v4_1);
      __m128i v3_1;
      qcpo__mm_unpackhi_epi8(&v3_1, &v4_0, &v4_1);
      __m128i v3_2;
      qcpo__mm_unpacklo_epi8(&v3_2, &v4_2, &v4_3);
      __m128i v3_3;
      qcpo__mm_unpackhi_epi8(&v3_3, &v4_2, &v4_3);
      __m128i v3_4;
      qcpo__mm_unpacklo_epi8(&v3_4, &v4_4, &v4_5);
      __m128i v3_5;
      qcpo__mm_unpackhi_epi8(&v3_5, &v4_4, &v4_5);
      __m128i v3_6;
      qcpo__mm_unpacklo_epi8(&v3_6, &v4_6, &v4_7);
      __m128i v3_7;
      qcpo__mm_unpackhi_epi8(&v3_7, &v4_6, &v4_7);
      __m128i v3_8;
      qcpo__mm_unpacklo_epi8(&v3_8, &v4_8, &v4_9);
      __m128i v3_9;
      qcpo__mm_unpackhi_epi8(&v3_9, &v4_8, &v4_9);
      __m128i v3_10;
      qcpo__mm_unpacklo_epi8(&v3_10, &v4_10, &v4_11);
      __m128i v3_11;
      qcpo__mm_unpackhi_epi8(&v3_11, &v4_10, &v4_11);
      __m128i v3_12;
      qcpo__mm_unpacklo_epi8(&v3_12, &v4_12, &v4_13);
      __m128i v3_13;
      qcpo__mm_unpackhi_epi8(&v3_13, &v4_12, &v4_13);
      __m128i v3_14;
      qcpo__mm_unpacklo_epi8(&v3_14, &v4_14, &v4_15);
      __m128i v3_15;
      qcpo__mm_unpackhi_epi8(&v3_15, &v4_14, &v4_15);
      __m128i v2_0;
      qcpo__mm_unpacklo_epi16(&v2_0, &v3_0, &v3_2);
      __m128i v2_1;
      qcpo__mm_unpackhi_epi16(&v2_1, &v3_0, &v3_2);
      __m128i v2_2;
      qcpo__mm_unpacklo_epi16(&v2_2, &v3_1, &v3_3);
      __m128i v2_3;
      qcpo__mm_unpackhi_epi16(&v2_3, &v3_1, &v3_3);
      __m128i v2_4;
      qcpo__mm_unpacklo_epi16(&v2_4, &v3_4, &v3_6);
      __m128i v2_5;
      qcpo__mm_unpackhi_epi16(&v2_5, &v3_4, &v3_6);
      __m128i v2_6;
      qcpo__mm_unpacklo_epi16(&v2_6, &v3_5, &v3_7);
      __m128i v2_7;
      qcpo__mm_unpackhi_epi16(&v2_7, &v3_5, &v3_7);
      __m128i v2_8;
      qcpo__mm_unpacklo_epi16(&v2_8, &v3_8, &v3_10);
      __m128i v2_9;
      qcpo__mm_unpackhi_epi16(&v2_9, &v3_8, &v3_10);
      __m128i v2_10;
      qcpo__mm_unpacklo_epi16(&v2_10, &v3_9, &v3_11);
      __m128i v2_11;
      qcpo__mm_unpackhi_epi16(&v2_11, &v3_9, &v3_11);
      __m128i v2_12;
      qcpo__mm_unpacklo_epi16(&v2_12, &v3_12, &v3_14);
      __m128i v2_13;
      qcpo__mm_unpackhi_epi16(&v2_13, &v3_12, &v3_14);
      __m128i v2_14;
      qcpo__mm_unpacklo_epi16(&v2_14, &v3_13, &v3_15);
      __m128i v2_15;
      qcpo__mm_unpackhi_epi16(&v2_15, &v3_13, &v3_15);
      __m128i v1_0;
      qcpo__mm_unpacklo_epi32(&v1_0, &v2_0, &v2_4);
      __m128i v1_1;
      qcpo__mm_unpackhi_epi32(&v1_1, &v2_0, &v2_4);
      __m128i v1_2;
      qcpo__mm_unpacklo_epi32(&v1_2, &v2_1, &v2_5);
      __m128i v1_3;
      qcpo__mm_unpackhi_epi32(&v1_3, &v2_1, &v2_5);
      __m128i v1_4;
      qcpo__mm_unpacklo_epi32(&v1_4, &v2_2, &v2_6);
      __m128i v1_5;
      qcpo__mm_unpackhi_epi32(&v1_5, &v2_2, &v2_6);
      __m128i v1_6;
      qcpo__mm_unpacklo_epi32(&v1_6, &v2_3, &v2_7);
      __m128i v1_7;
      qcpo__mm_unpackhi_epi32(&v1_7, &v2_3, &v2_7);
      __m128i v1_8;
      qcpo__mm_unpacklo_epi32(&v1_8, &v2_8, &v2_12);
      __m128i v1_9;
      qcpo__mm_unpackhi_epi32(&v1_9, &v2_8, &v2_12);
      __m128i v1_10;
      qcpo__mm_unpacklo_epi32(&v1_10, &v2_9, &v2_13);
      __m128i v1_11;
      qcpo__mm_unpackhi_epi32(&v1_11, &v2_9, &v2_13);
      __m128i v1_12;
      qcpo__mm_unpacklo_epi32(&v1_12, &v2_10, &v2_14);
      __m128i v1_13;
      qcpo__mm_unpackhi_epi32(&v1_13, &v2_10, &v2_14);
      __m128i v1_14;
      qcpo__mm_unpacklo_epi32(&v1_14, &v2_11, &v2_15);
      __m128i v1_15;
      qcpo__mm_unpackhi_epi32(&v1_15, &v2_11, &v2_15);
      __m128i v0_0;
      qcpo__mm_unpacklo_epi64(&v0_0, &v1_0, &v1_8);
      __m128i v0_1;
      qcpo__mm_unpackhi_epi64(&v0_1, &v1_0, &v1_8);
      __m128i v0_2;
      qcpo__mm_unpacklo_epi64(&v0_2, &v1_1, &v1_9);
      __m128i v0_3;
      qcpo__mm_unpackhi_epi64(&v0_3, &v1_1, &v1_9);
      __m128i v0_4;
      qcpo__mm_unpacklo_epi64(&v0_4, &v1_2, &v1_10);
      __m128i v0_5;
      qcpo__mm_unpackhi_epi64(&v0_5, &v1_2, &v1_10);
      __m128i v0_6;
      qcpo__mm_unpacklo_epi64(&v0_6, &v1_3, &v1_11);
      __m128i v0_7;
      qcpo__mm_unpackhi_epi64(&v0_7, &v1_3, &v1_11);
      __m128i v0_8;
      qcpo__mm_unpacklo_epi64(&v0_8, &v1_4, &v1_12);
      __m128i v0_9;
      qcpo__mm_unpackhi_epi64(&v0_9, &v1_4, &v1_12);
      __m128i v0_10;
      qcpo__mm_unpacklo_epi64(&v0_10, &v1_5, &v1_13);
      __m128i v0_11;
      qcpo__mm_unpackhi_epi64(&v0_11, &v1_5, &v1_13);
      __m128i v0_12;
      qcpo__mm_unpacklo_epi64(&v0_12, &v1_6, &v1_14);
      __m128i v0_13;
      qcpo__mm_unpackhi_epi64(&v0_13, &v1_6, &v1_14);
      __m128i v0_14;
      qcpo__mm_unpacklo_epi64(&v0_14, &v1_7, &v1_15);
      __m128i v0_15;
      qcpo__mm_unpackhi_epi64(&v0_15, &v1_7, &v1_15);
      if (bh & 8) {
        o = (uint8_t*) ((uintptr_t) o + oN_stride);
        qcpo__mm_storel_epi64((__m128i*) o, &v0_15);
        uint8_t *oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 15)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_14);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 15)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_13);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 13)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_12);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 13)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_11);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 11)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_10);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 11)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_9);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 9)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_8);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 9)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_7);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 7)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_6);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 7)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_5);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 5)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_4);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 5)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_3);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 3)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_2);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 3)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_1);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 1)) {
          o = oN;
        }
        qcpo__mm_storel_epi64((__m128i*) o, &v0_0);
        o += 8;
        __m128i qcpv_dup1;
        qcp_copy___m128i(&qcpv_dup1, &v0_0);
        {
          __m128i qcpv_t1;
          qcpo__mm_unpackhi_epi64(&qcpv_t1, &v0_0, &qcpv_dup1);
          qcp_copy___m128i(&v0_0, &qcpv_t1);
        }
        __m128i qcpv_dup2;
        qcp_copy___m128i(&qcpv_dup2, &v0_1);
        {
          __m128i qcpv_t2;
          qcpo__mm_unpackhi_epi64(&qcpv_t2, &v0_1, &qcpv_dup2);
          qcp_copy___m128i(&v0_1, &qcpv_t2);
        }
        __m128i qcpv_dup3;
        qcp_copy___m128i(&qcpv_dup3, &v0_2);
        {
          __m128i qcpv_t3;
          qcpo__mm_unpackhi_epi64(&qcpv_t3, &v0_2, &qcpv_dup3);
          qcp_copy___m128i(&v0_2, &qcpv_t3);
        }
        __m128i qcpv_dup4;
        qcp_copy___m128i(&qcpv_dup4, &v0_3);
        {
          __m128i qcpv_t4;
          qcpo__mm_unpackhi_epi64(&qcpv_t4, &v0_3, &qcpv_dup4);
          qcp_copy___m128i(&v0_3, &qcpv_t4);
        }
        __m128i qcpv_dup5;
        qcp_copy___m128i(&qcpv_dup5, &v0_4);
        {
          __m128i qcpv_t5;
          qcpo__mm_unpackhi_epi64(&qcpv_t5, &v0_4, &qcpv_dup5);
          qcp_copy___m128i(&v0_4, &qcpv_t5);
        }
        __m128i qcpv_dup6;
        qcp_copy___m128i(&qcpv_dup6, &v0_5);
        {
          __m128i qcpv_t6;
          qcpo__mm_unpackhi_epi64(&qcpv_t6, &v0_5, &qcpv_dup6);
          qcp_copy___m128i(&v0_5, &qcpv_t6);
        }
        __m128i qcpv_dup7;
        qcp_copy___m128i(&qcpv_dup7, &v0_6);
        {
          __m128i qcpv_t7;
          qcpo__mm_unpackhi_epi64(&qcpv_t7, &v0_6, &qcpv_dup7);
          qcp_copy___m128i(&v0_6, &qcpv_t7);
        }
        __m128i qcpv_dup8;
        qcp_copy___m128i(&qcpv_dup8, &v0_7);
        {
          __m128i qcpv_t8;
          qcpo__mm_unpackhi_epi64(&qcpv_t8, &v0_7, &qcpv_dup8);
          qcp_copy___m128i(&v0_7, &qcpv_t8);
        }
        __m128i qcpv_dup9;
        qcp_copy___m128i(&qcpv_dup9, &v0_8);
        {
          __m128i qcpv_t9;
          qcpo__mm_unpackhi_epi64(&qcpv_t9, &v0_8, &qcpv_dup9);
          qcp_copy___m128i(&v0_8, &qcpv_t9);
        }
        __m128i qcpv_dup10;
        qcp_copy___m128i(&qcpv_dup10, &v0_9);
        {
          __m128i qcpv_t10;
          qcpo__mm_unpackhi_epi64(&qcpv_t10, &v0_9, &qcpv_dup10);
          qcp_copy___m128i(&v0_9, &qcpv_t10);
        }
        __m128i qcpv_dup11;
        qcp_copy___m128i(&qcpv_dup11, &v0_10);
        {
          __m128i qcpv_t11;
          qcpo__mm_unpackhi_epi64(&qcpv_t11, &v0_10, &qcpv_dup11);
          qcp_copy___m128i(&v0_10, &qcpv_t11);
        }
        __m128i qcpv_dup12;
        qcp_copy___m128i(&qcpv_dup12, &v0_11);
        {
          __m128i qcpv_t12;
          qcpo__mm_unpackhi_epi64(&qcpv_t12, &v0_11, &qcpv_dup12);
          qcp_copy___m128i(&v0_11, &qcpv_t12);
        }
        __m128i qcpv_dup13;
        qcp_copy___m128i(&qcpv_dup13, &v0_12);
        {
          __m128i qcpv_t13;
          qcpo__mm_unpackhi_epi64(&qcpv_t13, &v0_12, &qcpv_dup13);
          qcp_copy___m128i(&v0_12, &qcpv_t13);
        }
        __m128i qcpv_dup14;
        qcp_copy___m128i(&qcpv_dup14, &v0_13);
        {
          __m128i qcpv_t14;
          qcpo__mm_unpackhi_epi64(&qcpv_t14, &v0_13, &qcpv_dup14);
          qcp_copy___m128i(&v0_13, &qcpv_t14);
        }
        __m128i qcpv_dup15;
        qcp_copy___m128i(&qcpv_dup15, &v0_14);
        {
          __m128i qcpv_t15;
          qcpo__mm_unpackhi_epi64(&qcpv_t15, &v0_14, &qcpv_dup15);
          qcp_copy___m128i(&v0_14, &qcpv_t15);
        }
        __m128i qcpv_dup16;
        qcp_copy___m128i(&qcpv_dup16, &v0_15);
        {
          __m128i qcpv_t16;
          qcpo__mm_unpackhi_epi64(&qcpv_t16, &v0_15, &qcpv_dup16);
          qcp_copy___m128i(&v0_15, &qcpv_t16);
        }
      }
      if (bh & 4) {
        o = (uint8_t*) ((uintptr_t) o + oN_stride);
        const int qcpv_h1 = qcpo__mm_cvtsi128_si32(&v0_15);
        unaligned_store_u32(o, (uint32_t) qcpv_h1);
        uint8_t *oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 15)) {
          o = oN;
        }
        const int qcpv_h2 = qcpo__mm_cvtsi128_si32(&v0_14);
        unaligned_store_u32(o, (uint32_t) qcpv_h2);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 15)) {
          o = oN;
        }
        const int qcpv_h3 = qcpo__mm_cvtsi128_si32(&v0_13);
        unaligned_store_u32(o, (uint32_t) qcpv_h3);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 13)) {
          o = oN;
        }
        const int qcpv_h4 = qcpo__mm_cvtsi128_si32(&v0_12);
        unaligned_store_u32(o, (uint32_t) qcpv_h4);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 13)) {
          o = oN;
        }
        const int qcpv_h5 = qcpo__mm_cvtsi128_si32(&v0_11);
        unaligned_store_u32(o, (uint32_t) qcpv_h5);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 11)) {
          o = oN;
        }
        const int qcpv_h6 = qcpo__mm_cvtsi128_si32(&v0_10);
        unaligned_store_u32(o, (uint32_t) qcpv_h6);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 11)) {
          o = oN;
        }
        const int qcpv_h7 = qcpo__mm_cvtsi128_si32(&v0_9);
        unaligned_store_u32(o, (uint32_t) qcpv_h7);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 9)) {
          o = oN;
        }
        const int qcpv_h8 = qcpo__mm_cvtsi128_si32(&v0_8);
        unaligned_store_u32(o, (uint32_t) qcpv_h8);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 9)) {
          o = oN;
        }
        const int qcpv_h9 = qcpo__mm_cvtsi128_si32(&v0_7);
        unaligned_store_u32(o, (uint32_t) qcpv_h9);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 7)) {
          o = oN;
        }
        const int qcpv_h10 = qcpo__mm_cvtsi128_si32(&v0_6);
        unaligned_store_u32(o, (uint32_t) qcpv_h10);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 7)) {
          o = oN;
        }
        const int qcpv_h11 = qcpo__mm_cvtsi128_si32(&v0_5);
        unaligned_store_u32(o, (uint32_t) qcpv_h11);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 5)) {
          o = oN;
        }
        const int qcpv_h12 = qcpo__mm_cvtsi128_si32(&v0_4);
        unaligned_store_u32(o, (uint32_t) qcpv_h12);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 5)) {
          o = oN;
        }
        const int qcpv_h13 = qcpo__mm_cvtsi128_si32(&v0_3);
        unaligned_store_u32(o, (uint32_t) qcpv_h13);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 3)) {
          o = oN;
        }
        const int qcpv_h14 = qcpo__mm_cvtsi128_si32(&v0_2);
        unaligned_store_u32(o, (uint32_t) qcpv_h14);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 3)) {
          o = oN;
        }
        const int qcpv_h15 = qcpo__mm_cvtsi128_si32(&v0_1);
        unaligned_store_u32(o, (uint32_t) qcpv_h15);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 1)) {
          o = oN;
        }
        const int qcpv_h16 = qcpo__mm_cvtsi128_si32(&v0_0);
        unaligned_store_u32(o, (uint32_t) qcpv_h16);
        o += 4;
        {
          __m128i qcpv_t17;
          qcpo__mm_srli_epi64(&qcpv_t17, &v0_0, 32);
          qcp_copy___m128i(&v0_0, &qcpv_t17);
        }
        {
          __m128i qcpv_t18;
          qcpo__mm_srli_epi64(&qcpv_t18, &v0_1, 32);
          qcp_copy___m128i(&v0_1, &qcpv_t18);
        }
        {
          __m128i qcpv_t19;
          qcpo__mm_srli_epi64(&qcpv_t19, &v0_2, 32);
          qcp_copy___m128i(&v0_2, &qcpv_t19);
        }
        {
          __m128i qcpv_t20;
          qcpo__mm_srli_epi64(&qcpv_t20, &v0_3, 32);
          qcp_copy___m128i(&v0_3, &qcpv_t20);
        }
        {
          __m128i qcpv_t21;
          qcpo__mm_srli_epi64(&qcpv_t21, &v0_4, 32);
          qcp_copy___m128i(&v0_4, &qcpv_t21);
        }
        {
          __m128i qcpv_t22;
          qcpo__mm_srli_epi64(&qcpv_t22, &v0_5, 32);
          qcp_copy___m128i(&v0_5, &qcpv_t22);
        }
        {
          __m128i qcpv_t23;
          qcpo__mm_srli_epi64(&qcpv_t23, &v0_6, 32);
          qcp_copy___m128i(&v0_6, &qcpv_t23);
        }
        {
          __m128i qcpv_t24;
          qcpo__mm_srli_epi64(&qcpv_t24, &v0_7, 32);
          qcp_copy___m128i(&v0_7, &qcpv_t24);
        }
        {
          __m128i qcpv_t25;
          qcpo__mm_srli_epi64(&qcpv_t25, &v0_8, 32);
          qcp_copy___m128i(&v0_8, &qcpv_t25);
        }
        {
          __m128i qcpv_t26;
          qcpo__mm_srli_epi64(&qcpv_t26, &v0_9, 32);
          qcp_copy___m128i(&v0_9, &qcpv_t26);
        }
        {
          __m128i qcpv_t27;
          qcpo__mm_srli_epi64(&qcpv_t27, &v0_10, 32);
          qcp_copy___m128i(&v0_10, &qcpv_t27);
        }
        {
          __m128i qcpv_t28;
          qcpo__mm_srli_epi64(&qcpv_t28, &v0_11, 32);
          qcp_copy___m128i(&v0_11, &qcpv_t28);
        }
        {
          __m128i qcpv_t29;
          qcpo__mm_srli_epi64(&qcpv_t29, &v0_12, 32);
          qcp_copy___m128i(&v0_12, &qcpv_t29);
        }
        {
          __m128i qcpv_t30;
          qcpo__mm_srli_epi64(&qcpv_t30, &v0_13, 32);
          qcp_copy___m128i(&v0_13, &qcpv_t30);
        }
        {
          __m128i qcpv_t31;
          qcpo__mm_srli_epi64(&qcpv_t31, &v0_14, 32);
          qcp_copy___m128i(&v0_14, &qcpv_t31);
        }
        {
          __m128i qcpv_t32;
          qcpo__mm_srli_epi64(&qcpv_t32, &v0_15, 32);
          qcp_copy___m128i(&v0_15, &qcpv_t32);
        }
      }
      if (bh & 2) {
        o = (uint8_t*) ((uintptr_t) o + oN_stride);
        const int qcpv_h17 = qcpo__mm_cvtsi128_si32(&v0_15);
        unaligned_store_u16(o, (uint16_t) qcpv_h17);
        uint8_t* oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 15)) {
          o = oN;
        }
        const int qcpv_h18 = qcpo__mm_cvtsi128_si32(&v0_14);
        unaligned_store_u16(o, (uint16_t) qcpv_h18);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 15)) {
          o = oN;
        }
        const int qcpv_h19 = qcpo__mm_cvtsi128_si32(&v0_13);
        unaligned_store_u16(o, (uint16_t) qcpv_h19);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 13)) {
          o = oN;
        }
        const int qcpv_h20 = qcpo__mm_cvtsi128_si32(&v0_12);
        unaligned_store_u16(o, (uint16_t) qcpv_h20);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 13)) {
          o = oN;
        }
        const int qcpv_h21 = qcpo__mm_cvtsi128_si32(&v0_11);
        unaligned_store_u16(o, (uint16_t) qcpv_h21);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 11)) {
          o = oN;
        }
        const int qcpv_h22 = qcpo__mm_cvtsi128_si32(&v0_10);
        unaligned_store_u16(o, (uint16_t) qcpv_h22);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 11)) {
          o = oN;
        }
        const int qcpv_h23 = qcpo__mm_cvtsi128_si32(&v0_9);
        unaligned_store_u16(o, (uint16_t) qcpv_h23);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 9)) {
          o = oN;
        }
        const int qcpv_h24 = qcpo__mm_cvtsi128_si32(&v0_8);
        unaligned_store_u16(o, (uint16_t) qcpv_h24);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 9)) {
          o = oN;
        }
        const int qcpv_h25 = qcpo__mm_cvtsi128_si32(&v0_7);
        unaligned_store_u16(o, (uint16_t) qcpv_h25);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 7)) {
          o = oN;
        }
        const int qcpv_h26 = qcpo__mm_cvtsi128_si32(&v0_6);
        unaligned_store_u16(o, (uint16_t) qcpv_h26);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 7)) {
          o = oN;
        }
        const int qcpv_h27 = qcpo__mm_cvtsi128_si32(&v0_5);
        unaligned_store_u16(o, (uint16_t) qcpv_h27);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 5)) {
          o = oN;
        }
        const int qcpv_h28 = qcpo__mm_cvtsi128_si32(&v0_4);
        unaligned_store_u16(o, (uint16_t) qcpv_h28);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 5)) {
          o = oN;
        }
        const int qcpv_h29 = qcpo__mm_cvtsi128_si32(&v0_3);
        unaligned_store_u16(o, (uint16_t) qcpv_h29);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 3)) {
          o = oN;
        }
        const int qcpv_h30 = qcpo__mm_cvtsi128_si32(&v0_2);
        unaligned_store_u16(o, (uint16_t) qcpv_h30);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 3)) {
          o = oN;
        }
        const int qcpv_h31 = qcpo__mm_cvtsi128_si32(&v0_1);
        unaligned_store_u16(o, (uint16_t) qcpv_h31);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 1)) {
          o = oN;
        }
        const int qcpv_h32 = qcpo__mm_cvtsi128_si32(&v0_0);
        unaligned_store_u16(o, (uint16_t) qcpv_h32);
        o += 2;
        {
          __m128i qcpv_t33;
          qcpo__mm_srli_epi32(&qcpv_t33, &v0_0, 16);
          qcp_copy___m128i(&v0_0, &qcpv_t33);
        }
        {
          __m128i qcpv_t34;
          qcpo__mm_srli_epi32(&qcpv_t34, &v0_1, 16);
          qcp_copy___m128i(&v0_1, &qcpv_t34);
        }
        {
          __m128i qcpv_t35;
          qcpo__mm_srli_epi32(&qcpv_t35, &v0_2, 16);
          qcp_copy___m128i(&v0_2, &qcpv_t35);
        }
        {
          __m128i qcpv_t36;
          qcpo__mm_srli_epi32(&qcpv_t36, &v0_3, 16);
          qcp_copy___m128i(&v0_3, &qcpv_t36);
        }
        {
          __m128i qcpv_t37;
          qcpo__mm_srli_epi32(&qcpv_t37, &v0_4, 16);
          qcp_copy___m128i(&v0_4, &qcpv_t37);
        }
        {
          __m128i qcpv_t38;
          qcpo__mm_srli_epi32(&qcpv_t38, &v0_5, 16);
          qcp_copy___m128i(&v0_5, &qcpv_t38);
        }
        {
          __m128i qcpv_t39;
          qcpo__mm_srli_epi32(&qcpv_t39, &v0_6, 16);
          qcp_copy___m128i(&v0_6, &qcpv_t39);
        }
        {
          __m128i qcpv_t40;
          qcpo__mm_srli_epi32(&qcpv_t40, &v0_7, 16);
          qcp_copy___m128i(&v0_7, &qcpv_t40);
        }
        {
          __m128i qcpv_t41;
          qcpo__mm_srli_epi32(&qcpv_t41, &v0_8, 16);
          qcp_copy___m128i(&v0_8, &qcpv_t41);
        }
        {
          __m128i qcpv_t42;
          qcpo__mm_srli_epi32(&qcpv_t42, &v0_9, 16);
          qcp_copy___m128i(&v0_9, &qcpv_t42);
        }
        {
          __m128i qcpv_t43;
          qcpo__mm_srli_epi32(&qcpv_t43, &v0_10, 16);
          qcp_copy___m128i(&v0_10, &qcpv_t43);
        }
        {
          __m128i qcpv_t44;
          qcpo__mm_srli_epi32(&qcpv_t44, &v0_11, 16);
          qcp_copy___m128i(&v0_11, &qcpv_t44);
        }
        {
          __m128i qcpv_t45;
          qcpo__mm_srli_epi32(&qcpv_t45, &v0_12, 16);
          qcp_copy___m128i(&v0_12, &qcpv_t45);
        }
        {
          __m128i qcpv_t46;
          qcpo__mm_srli_epi32(&qcpv_t46, &v0_13, 16);
          qcp_copy___m128i(&v0_13, &qcpv_t46);
        }
        {
          __m128i qcpv_t47;
          qcpo__mm_srli_epi32(&qcpv_t47, &v0_14, 16);
          qcp_copy___m128i(&v0_14, &qcpv_t47);
        }
        {
          __m128i qcpv_t48;
          qcpo__mm_srli_epi32(&qcpv_t48, &v0_15, 16);
          qcp_copy___m128i(&v0_15, &qcpv_t48);
        }
      }
      if (bh & 1) {
        o = (uint8_t*) ((uintptr_t) o + oN_stride);
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_15);
        uint8_t* oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 15)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_14);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 15)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_13);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 13)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_12);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 13)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_11);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 11)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_10);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 11)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_9);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 9)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_8);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 9)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_7);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 7)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_6);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 7)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_5);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 5)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_4);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 5)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_3);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 3)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_2);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width >= 3)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_1);
        oN = (uint8_t*) ((uintptr_t) o + minus_output_stride);
        if (!!(block_width > 1)) {
          o = oN;
        }
        *o = (uint8_t) qcpo__mm_cvtsi128_si32(&v0_0);
      }
    }
    i0 = (const uint8_t*) ((uintptr_t) i0 + input_reset);
    o = (uint8_t*) ((uintptr_t) o + output_reset);
    block_width = doz(block_width, tile_width);
    if (!(block_width != 0)) break;  /* R58: moved from the do-while condition */
  }
}
