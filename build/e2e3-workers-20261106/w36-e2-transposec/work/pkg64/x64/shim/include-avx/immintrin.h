#ifndef VEKTO_SHIM_IMMINTRIN_H
#define VEKTO_SHIM_IMMINTRIN_H
#include <stddef.h>
#include <stdint.h>
/* Vekto C shim for the AVX intrinsics used by XNNPACK x64-transposec-4x4-reuse-multi-avx (declarations only;
   the contracts are in the shared contract library, register layouts as in x86_contracts.h). */
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef struct __m256d { unsigned int s[8]; } __m256d;
typedef struct __m128d { unsigned int s[4]; } __m128d;
typedef __m256i __m256i_u;
__m256i _mm256_loadu_si256(const __m256i_u* a0);
__m256d _mm256_maskload_pd(const double* a0, __m256i a1);
__m256d _mm256_unpacklo_pd(__m256d a0, __m256d a1);
__m256d _mm256_unpackhi_pd(__m256d a0, __m256d a1);
__m256d _mm256_insertf128_pd(__m256d a0, __m128d a1, int imm);
__m128d _mm256_castpd256_pd128(__m256d a0);
__m256d _mm256_permute2f128_pd(__m256d a0, __m256d a1, int imm);
void _mm256_storeu_pd(double* a0, __m256d a1);
void _mm_storeu_pd(double* a0, __m128d a1);
__m128d _mm256_extractf128_pd(__m256d a0, int imm);
void _mm_storel_pd(double* a0, __m128d a1);
__m256d _mm256_undefined_pd(void);
#endif
