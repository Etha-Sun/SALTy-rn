// Copyright 2022 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.
/* [VEKTO-M] assert is compiled out (NDEBUG build of XNNPACK); the asserted conditions are part of the input domain of the contract. */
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
/* Vekto C shim for the SSSE3 / SSE2 intrinsics used by XNNPACK x24-transposec-4x4-ssse3 (declarations only;
   the contracts are in the shared contract library). */
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef __m128i __m128i_u;



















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
void xnn_x24_transposec_ukernel__4x4_ssse3(
    const void *input,
    void * output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
{
  /* R64: aligned(16) recorded in alignments.json */ const uint8_t pos0[16] = {0, 4, 8, 2, 6, 10, 1, 5, 9, 3, 7, 11, -1, -1, -1, -1};
  /* R64: aligned(16) recorded in alignments.json */ const uint8_t pos1[16] = {4, 8, 12, 6, 10, 14, 5, 9, 13, 7, 11, 15, -1, -1, -1, -1};
  /* R64: aligned(16) recorded in alignments.json */ const uint8_t pos2[16] = {12, -1, -1, 14, -1, -1, 13, -1, -1, 15, -1, -1, -1, -1, -1, -1};
  /* R64: aligned(16) recorded in alignments.json */ const uint8_t pos3[16] = {-1, 0, 4, -1, 2, 6, -1, 1, 5, -1, 3, 7, -1, -1, -1, -1};
  /* R64: aligned(16) recorded in alignments.json */ const uint8_t pos4[16] = {8, 12, -1, 10, 14, -1, 9, 13, -1, 11, 15, -1, -1, -1, -1, -1};
  /* R64: aligned(16) recorded in alignments.json */ const uint8_t pos5[16] = {-1, -1, 0, -1, -1, 2, -1, -1, 1, -1, -1, 3, -1, -1, -1, -1};
  ((void) 0);
  ((void) 0);
  ((void) 0);
  ((void) 0);
  const size_t tile_height = 4;
  const size_t tile_width = 4;
  const size_t tile_wbytes = tile_width * 3;
  const size_t input_reset = tile_wbytes - round_down_po2(block_height, tile_height) * input_stride;
  const size_t output_reset = tile_width * output_stride - block_height * 3;
  const size_t tile_stride = tile_height * input_stride;
  const uint8_t* i0 = (const uint8_t*) input;
  const uint8_t* i1 = (const uint8_t*) ((uintptr_t) i0 + input_stride);
  const uint8_t* i2 = (const uint8_t*) ((uintptr_t) i1 + input_stride);
  const uint8_t* i3 = (const uint8_t*) ((uintptr_t) i2 + input_stride);
  uint8_t* o0 = (uint8_t*) output;
  uint8_t* o1 = (uint8_t*) ((uintptr_t) o0 + output_stride);
  uint8_t* o2 = (uint8_t*) ((uintptr_t) o1 + output_stride);
  uint8_t* o3 = (uint8_t*) ((uintptr_t) o2 + output_stride);
  __m128i vperm0;
  qcpo__mm_load_si128(&vperm0, (const __m128i*) pos0);
  __m128i vperm1;
  qcpo__mm_load_si128(&vperm1, (const __m128i*) pos1);
  __m128i vperm2;
  qcpo__mm_load_si128(&vperm2, (const __m128i*) pos2);
  __m128i vperm3;
  qcpo__mm_load_si128(&vperm3, (const __m128i*) pos3);
  __m128i vperm4;
  qcpo__mm_load_si128(&vperm4, (const __m128i*) pos4);
  __m128i vperm5;
  qcpo__mm_load_si128(&vperm5, (const __m128i*) pos5);
  while (1) {
    if (!!(block_width < 2)) {
      o1 = o0;
    }
    if (!!(block_width <= 2)) {
      o2 = o0;
    }
    if (!!(block_width < 4)) {
      o3 = o0;
    }
    size_t bh = block_height;
    for (; bh >= 4; bh -= 4) {
      __m128i v0;
      qcpo__mm_loadu_si128(&v0, (const __m128i*) i0);
      __m128i v1;
      qcpo__mm_loadu_si128(&v1, (const __m128i*) i1);
      __m128i v2;
      qcpo__mm_loadu_si128(&v2, (const __m128i*) i2);
      __m128i v3;
      qcpo__mm_loadu_si128(&v3, (const __m128i*) i3);
      i0 = (const uint8_t*) ((uintptr_t) i0 + tile_stride);
      i1 = (const uint8_t*) ((uintptr_t) i1 + tile_stride);
      i2 = (const uint8_t*) ((uintptr_t) i2 + tile_stride);
      i3 = (const uint8_t*) ((uintptr_t) i3 + tile_stride);
      __m128i v1_0;
      qcpo__mm_unpacklo_epi8(&v1_0, &v0, &v1);
      __m128i v1_1;
      qcpo__mm_unpackhi_epi8(&v1_1, &v0, &v1);
      __m128i v1_2;
      qcpo__mm_unpacklo_epi8(&v1_2, &v2, &v3);
      __m128i v1_3;
      qcpo__mm_unpackhi_epi8(&v1_3, &v2, &v3);
      __m128i v3_0;
      qcpo__mm_unpacklo_epi8(&v3_0, &v1_0, &v1_2);
      __m128i v3_1;
      qcpo__mm_unpackhi_epi8(&v3_1, &v1_0, &v1_2);
      __m128i v3_2;
      qcpo__mm_unpacklo_epi8(&v3_2, &v1_1, &v1_3);
      __m128i v4_0;
      qcpo__mm_shuffle_epi8(&v4_0, &v3_0, &vperm0);
      __m128i qcpv_h1;
      qcpo__mm_shuffle_epi8(&qcpv_h1, &v3_0, &vperm2);
      __m128i qcpv_h2;
      qcpo__mm_shuffle_epi8(&qcpv_h2, &v3_1, &vperm3);
      __m128i v4_1;
      qcpo__mm_or_si128(&v4_1, &qcpv_h1, &qcpv_h2);
      __m128i qcpv_h3;
      qcpo__mm_shuffle_epi8(&qcpv_h3, &v3_1, &vperm4);
      __m128i qcpv_h4;
      qcpo__mm_shuffle_epi8(&qcpv_h4, &v3_2, &vperm5);
      __m128i v4_2;
      qcpo__mm_or_si128(&v4_2, &qcpv_h3, &qcpv_h4);
      __m128i v4_3;
      qcpo__mm_shuffle_epi8(&v4_3, &v3_2, &vperm1);
      qcpo__mm_storel_epi64((__m128i*) o3, &v4_3);
      qcpo__mm_storel_epi64((__m128i*) o2, &v4_2);
      qcpo__mm_storel_epi64((__m128i*) o1, &v4_1);
      qcpo__mm_storel_epi64((__m128i*) o0, &v4_0);
      o3 += 8;
      o2 += 8;
      o1 += 8;
      o0 += 8;
      __m128i qcpv_dup1;
      qcp_copy___m128i(&qcpv_dup1, &v4_3);
      {
        __m128i qcpv_t1;
        qcpo__mm_unpackhi_epi64(&qcpv_t1, &v4_3, &qcpv_dup1);
        qcp_copy___m128i(&v4_3, &qcpv_t1);
      }
      const int qcpv_h5 = qcpo__mm_cvtsi128_si32(&v4_3);
      unaligned_store_u32(o3, (uint32_t) qcpv_h5);
      __m128i qcpv_dup2;
      qcp_copy___m128i(&qcpv_dup2, &v4_2);
      {
        __m128i qcpv_t2;
        qcpo__mm_unpackhi_epi64(&qcpv_t2, &v4_2, &qcpv_dup2);
        qcp_copy___m128i(&v4_2, &qcpv_t2);
      }
      const int qcpv_h6 = qcpo__mm_cvtsi128_si32(&v4_2);
      unaligned_store_u32(o2, (uint32_t) qcpv_h6);
      __m128i qcpv_dup3;
      qcp_copy___m128i(&qcpv_dup3, &v4_1);
      {
        __m128i qcpv_t3;
        qcpo__mm_unpackhi_epi64(&qcpv_t3, &v4_1, &qcpv_dup3);
        qcp_copy___m128i(&v4_1, &qcpv_t3);
      }
      const int qcpv_h7 = qcpo__mm_cvtsi128_si32(&v4_1);
      unaligned_store_u32(o1, (uint32_t) qcpv_h7);
      __m128i qcpv_dup4;
      qcp_copy___m128i(&qcpv_dup4, &v4_0);
      {
        __m128i qcpv_t4;
        qcpo__mm_unpackhi_epi64(&qcpv_t4, &v4_0, &qcpv_dup4);
        qcp_copy___m128i(&v4_0, &qcpv_t4);
      }
      const int qcpv_h8 = qcpo__mm_cvtsi128_si32(&v4_0);
      unaligned_store_u32(o0, (uint32_t) qcpv_h8);
      o3 += 4;
      o2 += 4;
      o1 += 4;
      o0 += 4;
    }
    if (bh != 0) {
      if (!!(bh <= 2)) {
        i2 = i0;
      }
      if (!!(bh < 2)) {
        i1 = i0;
      }
      __m128i v0;
      qcpo__mm_loadu_si128(&v0, (const __m128i*) i0);
      __m128i v1;
      qcpo__mm_loadu_si128(&v1, (const __m128i*) i1);
      __m128i v2;
      qcpo__mm_loadu_si128(&v2, (const __m128i*) i2);
      __m128i v1_0;
      qcpo__mm_unpacklo_epi8(&v1_0, &v0, &v1);
      __m128i v1_1;
      qcpo__mm_unpackhi_epi8(&v1_1, &v0, &v1);
      __m128i qcpv_dup5;
      qcp_copy___m128i(&qcpv_dup5, &v2);
      __m128i v1_2;
      qcpo__mm_unpacklo_epi8(&v1_2, &v2, &qcpv_dup5);
      __m128i qcpv_dup6;
      qcp_copy___m128i(&qcpv_dup6, &v2);
      __m128i v1_3;
      qcpo__mm_unpackhi_epi8(&v1_3, &v2, &qcpv_dup6);
      __m128i v3_0;
      qcpo__mm_unpacklo_epi8(&v3_0, &v1_0, &v1_2);
      __m128i v3_1;
      qcpo__mm_unpackhi_epi8(&v3_1, &v1_0, &v1_2);
      __m128i v3_2;
      qcpo__mm_unpacklo_epi8(&v3_2, &v1_1, &v1_3);
      __m128i v4_0;
      qcpo__mm_shuffle_epi8(&v4_0, &v3_0, &vperm0);
      __m128i qcpv_h9;
      qcpo__mm_shuffle_epi8(&qcpv_h9, &v3_0, &vperm2);
      __m128i qcpv_h10;
      qcpo__mm_shuffle_epi8(&qcpv_h10, &v3_1, &vperm3);
      __m128i v4_1;
      qcpo__mm_or_si128(&v4_1, &qcpv_h9, &qcpv_h10);
      __m128i qcpv_h11;
      qcpo__mm_shuffle_epi8(&qcpv_h11, &v3_1, &vperm4);
      __m128i qcpv_h12;
      qcpo__mm_shuffle_epi8(&qcpv_h12, &v3_2, &vperm5);
      __m128i v4_2;
      qcpo__mm_or_si128(&v4_2, &qcpv_h11, &qcpv_h12);
      __m128i v4_3;
      qcpo__mm_shuffle_epi8(&v4_3, &v3_2, &vperm1);
      if (bh & 2) {
        const int qcpv_h13 = qcpo__mm_cvtsi128_si32(&v4_3);
        unaligned_store_u32(o3, (uint32_t) qcpv_h13);
        const int qcpv_h14 = qcpo__mm_cvtsi128_si32(&v4_2);
        unaligned_store_u32(o2, (uint32_t) qcpv_h14);
        const int qcpv_h15 = qcpo__mm_cvtsi128_si32(&v4_1);
        unaligned_store_u32(o1, (uint32_t) qcpv_h15);
        const int qcpv_h16 = qcpo__mm_cvtsi128_si32(&v4_0);
        unaligned_store_u32(o0, (uint32_t) qcpv_h16);
        o3 += 4;
        o2 += 4;
        o1 += 4;
        o0 += 4;
        const int qcpv_h17 = qcpo__mm_extract_epi16(&v4_3, 2);
        unaligned_store_u16(o3, (uint16_t) qcpv_h17);
        const int qcpv_h18 = qcpo__mm_extract_epi16(&v4_2, 2);
        unaligned_store_u16(o2, (uint16_t) qcpv_h18);
        const int qcpv_h19 = qcpo__mm_extract_epi16(&v4_1, 2);
        unaligned_store_u16(o1, (uint16_t) qcpv_h19);
        const int qcpv_h20 = qcpo__mm_extract_epi16(&v4_0, 2);
        unaligned_store_u16(o0, (uint16_t) qcpv_h20);
        o3 += 2;
        o2 += 2;
        o1 += 2;
        o0 += 2;
        {
          __m128i qcpv_t5;
          qcpo__mm_bsrli_si128(&qcpv_t5, &v4_3, 6);
          qcp_copy___m128i(&v4_3, &qcpv_t5);
        }
        {
          __m128i qcpv_t6;
          qcpo__mm_bsrli_si128(&qcpv_t6, &v4_2, 6);
          qcp_copy___m128i(&v4_2, &qcpv_t6);
        }
        {
          __m128i qcpv_t7;
          qcpo__mm_bsrli_si128(&qcpv_t7, &v4_1, 6);
          qcp_copy___m128i(&v4_1, &qcpv_t7);
        }
        {
          __m128i qcpv_t8;
          qcpo__mm_bsrli_si128(&qcpv_t8, &v4_0, 6);
          qcp_copy___m128i(&v4_0, &qcpv_t8);
        }
      }
      if (bh & 1) {
        const int qcpv_h21 = qcpo__mm_cvtsi128_si32(&v4_3);
        unaligned_store_u16(o3, (uint16_t) qcpv_h21);
        const int qcpv_h22 = qcpo__mm_cvtsi128_si32(&v4_2);
        unaligned_store_u16(o2, (uint16_t) qcpv_h22);
        const int qcpv_h23 = qcpo__mm_cvtsi128_si32(&v4_1);
        unaligned_store_u16(o1, (uint16_t) qcpv_h23);
        const int qcpv_h24 = qcpo__mm_cvtsi128_si32(&v4_0);
        unaligned_store_u16(o0, (uint16_t) qcpv_h24);
        o3 += 2;
        o2 += 2;
        o1 += 2;
        o0 += 2;
        __m128i qcpv_h25;
        qcpo__mm_bsrli_si128(&qcpv_h25, &v4_3, 2);
        *((uint8_t*) o3) = (uint8_t) qcpo__mm_cvtsi128_si32(&qcpv_h25);
        __m128i qcpv_h26;
        qcpo__mm_bsrli_si128(&qcpv_h26, &v4_2, 2);
        *((uint8_t*) o2) = (uint8_t) qcpo__mm_cvtsi128_si32(&qcpv_h26);
        __m128i qcpv_h27;
        qcpo__mm_bsrli_si128(&qcpv_h27, &v4_1, 2);
        *((uint8_t*) o1) = (uint8_t) qcpo__mm_cvtsi128_si32(&qcpv_h27);
        __m128i qcpv_h28;
        qcpo__mm_bsrli_si128(&qcpv_h28, &v4_0, 2);
        *((uint8_t*) o0) = (uint8_t) qcpo__mm_cvtsi128_si32(&qcpv_h28);
        o3 += 1;
        o2 += 1;
        o1 += 1;
        o0 += 1;
      }
    }
    i0 = (const uint8_t*) ((uintptr_t) i0 + input_reset);
    i1 = (const uint8_t*) ((uintptr_t) i0 + input_stride);
    i2 = (const uint8_t*) ((uintptr_t) i1 + input_stride);
    i3 = (const uint8_t*) ((uintptr_t) i2 + input_stride);
    o0 = (uint8_t*) ((uintptr_t) o0 + output_reset);
    o1 = (uint8_t*) ((uintptr_t) o1 + output_reset);
    o2 = (uint8_t*) ((uintptr_t) o2 + output_reset);
    o3 = (uint8_t*) ((uintptr_t) o3 + output_reset);
    block_width = doz(block_width, tile_width);
    if (!(block_width != 0)) break;  /* R58: moved from the do-while condition */
  }
}
