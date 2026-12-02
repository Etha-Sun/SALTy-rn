#!/usr/bin/env python3
"""Generates contracts/include/immintrin.h and src/xnnpack/intrinsics-polyfill.h: the declaration-only x86 header used when the
verbatim AVX2 kernel is preprocessed (gcc -E).  A vector is a struct holding an array of 32-bit words (little endian); the contracts in
contracts/avx/qcpo_avx.h are written against the same types.  usage: gen_shim_x86.py <include-dir> (separate from the NEON include dir: adds XNN_FORCE_REALIZATION exactly as the original defines it for x86/GNUC)"""
import os
import sys

import shutil
import shutil
d = sys.argv[1]
os.makedirs(os.path.join(d, "src/xnnpack"), exist_ok=True)
src = os.path.dirname(os.path.abspath(__file__))
for f in ("assert.h", "stddef.h", "stdint.h", "src/xnnpack/microparams.h", "src/xnnpack/vbinary.h"):
    shutil.copy(os.path.join(src, f), os.path.join(d, f))
c = open(os.path.join(src, "src/xnnpack/common.h")).read()
assert c.endswith("#endif\n")
c = c[:-len("#endif\n")] + '#define XNN_FORCE_REALIZATION(x) __asm volatile("" ::"m"(x));\n#endif\n'
open(os.path.join(d, "src/xnnpack/common.h"), "w").write(c)
h = """#ifndef VEKTO_SHIM_IMMINTRIN_H
#define VEKTO_SHIM_IMMINTRIN_H
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef __m128i __m128i_u;
#define _MM_SHUFFLE(z, y, x, w) (((z) << 6) | ((y) << 4) | ((x) << 2) | (w))
__m256i _mm256_set1_epi32(int a);
__m256i _mm256_set1_epi16(short a);
__m128i _mm_set1_epi64x(long long a);
__m128i _mm_set1_epi8(char a);
__m128i _mm_loadl_epi64(const __m128i_u* p);
__m256i _mm256_cvtepi8_epi32(__m128i a);
__m256i _mm256_mullo_epi32(__m256i a, __m256i b);
__m256i _mm256_add_epi32(__m256i a, __m256i b);
__m256i _mm256_sra_epi32(__m256i a, __m128i count);
__m256i _mm256_packs_epi32(__m256i a, __m256i b);
__m256i _mm256_adds_epi16(__m256i a, __m256i b);
__m128i _mm256_castsi256_si128(__m256i a);
__m128i _mm256_extracti128_si256(__m256i a, int imm);
__m128i _mm_packs_epi16(__m128i a, __m128i b);
__m128i _mm_packs_epi32(__m128i a, __m128i b);
__m128i _mm_adds_epi16(__m128i a, __m128i b);
__m128i _mm_shuffle_epi32(__m128i a, int imm);
__m128i _mm_max_epi8(__m128i a, __m128i b);
__m128i _mm_min_epi8(__m128i a, __m128i b);
__m128i _mm_srli_epi64(__m128i a, int imm);
__m128i _mm_srli_epi32(__m128i a, int imm);
void _mm_storel_epi64(__m128i_u* p, __m128i a);
void _mm_storeu_si128(__m128i_u* p, __m128i a);
void _mm_storeu_si16(void* p, __m128i a);
void _mm_storeu_si32(void* p, __m128i a);
int _mm_extract_epi8(__m128i a, int imm);
#endif
"""
open(os.path.join(d, "immintrin.h"), "w").write(h)
open(os.path.join(d, "src/xnnpack/intrinsics-polyfill.h"), "w").write("#ifndef VEKTO_SHIM_INTRINSICS_POLYFILL_H\n#define VEKTO_SHIM_INTRINSICS_POLYFILL_H\n#endif\n")
