#ifndef VEKTO_SHIM_IMMINTRIN_H
#define VEKTO_SHIM_IMMINTRIN_H
typedef struct __m256 { unsigned int s[8]; } __m256;
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef struct __m128 { unsigned int s[4]; } __m128;
typedef struct __m128i { unsigned int s[4]; } __m128i;
typedef float __m64;
static inline __attribute__((__always_inline__)) __m128 _mm_movehl_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm256_castps256_ps128(__m256 a0) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm256_extractf128_ps(__m256 a0, int a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_movehdup_ps(__m128 a0) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) float _mm_cvtss_f32(__m128 a0) { return 0.0f; }
static inline __attribute__((__always_inline__)) __m128 _mm_min_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_max_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_add_ps(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_min_ss(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_max_ss(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) __m128 _mm_add_ss(__m128 a0, __m128 a1) { __m128 r; return r; }
static inline __attribute__((__always_inline__)) void _mm_storeu_ps(float* a0, __m128 a1) { }
static inline __attribute__((__always_inline__)) void _mm_store_ss(float* a0, __m128 a1) { }
static inline __attribute__((__always_inline__)) void _mm_storel_pi(__m64* a0, __m128 a1) { }
static inline __attribute__((__always_inline__)) __m256 _mm256_set1_ps(float a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_and_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_xor_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_or_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_andnot_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_sub_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_add_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_mul_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_div_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_min_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_max_ps(__m256 a0, __m256 a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) void _mm256_storeu_ps(float* a0, __m256 a1) { }
static inline __attribute__((__always_inline__)) void _mm256_store_ps(float* a0, __m256 a1) { }
static inline __attribute__((__always_inline__)) __m256 _mm256_sqrt_ps(__m256 a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_setzero_ps(void) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_set1_epi32(int a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_rsqrt_ps(__m256 a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_round_ps(__m256 a0, int a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_rcp_ps(__m256 a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_maskload_ps(const float* a0, __m256i a1) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_loadu_si256(const __m256i* a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_loadu_ps(const float* a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_load_ps(const float* a0) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256 _mm256_castsi256_ps(__m256i a0) { __m256 r; return r; }
#define _MM_FROUND_TO_NEAREST_INT 0x00
#define _MM_FROUND_NO_EXC 0x08
#define _CMP_EQ_OQ 0x00
#define _CMP_NEQ_OQ 0x0C
static inline __attribute__((__always_inline__)) __m256 _mm256_cmp_ps(__m256 a0, __m256 a1, int a2) { __m256 r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_castps_si256(__m256 a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_castsi128_si256(__m128i a0) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm256_castsi256_si128(__m256i a0) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm256_extractf128_si256(__m256i a0, int a1) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m256i _mm256_insertf128_si256(__m256i a0, __m128i a1, int a2) { __m256i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm_slli_epi32(__m128i a0, int a1) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm_srai_epi32(__m128i a0, int a1) { __m128i r; return r; }
static inline __attribute__((__always_inline__)) __m128i _mm_srli_epi32(__m128i a0, int a1) { __m128i r; return r; }
#endif
