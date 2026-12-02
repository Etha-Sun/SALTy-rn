#ifndef VEKTO_SHIM_IMMINTRIN_H
#define VEKTO_SHIM_IMMINTRIN_H
#include <stddef.h>
#include <stdint.h>
/* Vekto C shim for the SSE2 intrinsics used by XNNPACK x8-transposec-16x16-reuse-mov-sse2 (declarations only;
   the contracts are in the shared contract library). */
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef __m128i __m128i_u;
__m128i _mm_loadu_si128(const __m128i_u* a0);
void _mm_storeu_si128(__m128i_u* a0, __m128i a1);
void _mm_storel_epi64(__m128i_u* a0, __m128i a1);
__m128i _mm_undefined_si128(void);
__m128i _mm_unpacklo_epi8(__m128i a0, __m128i a1);
__m128i _mm_unpackhi_epi8(__m128i a0, __m128i a1);
__m128i _mm_unpacklo_epi16(__m128i a0, __m128i a1);
__m128i _mm_unpackhi_epi16(__m128i a0, __m128i a1);
__m128i _mm_unpacklo_epi32(__m128i a0, __m128i a1);
__m128i _mm_unpackhi_epi32(__m128i a0, __m128i a1);
__m128i _mm_unpacklo_epi64(__m128i a0, __m128i a1);
__m128i _mm_unpackhi_epi64(__m128i a0, __m128i a1);
__m128i _mm_srli_epi64(__m128i a0, int imm);
__m128i _mm_srli_epi32(__m128i a0, int imm);
int _mm_cvtsi128_si32(__m128i a0);
#endif
