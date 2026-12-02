#ifndef VEKTO_SHIM_EMMINTRIN_H
#define VEKTO_SHIM_EMMINTRIN_H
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
#endif
