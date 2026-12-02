#ifndef VEKTO_SHIM_IMMINTRIN_H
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
