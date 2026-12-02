// Differential-test driver for the AVX intrinsics modelled in AvxLanes.v.  Each output line:
//   <op> <in1> <in2> <in3> <result>   (hex u32; unused inputs 0; for slli_epi32 in2 = immediate count)
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint32_t *A, *B, *M;
static size_t L;
static void pr(const char* op, uint32_t a, uint32_t b, uint32_t c, uint32_t r) {
  printf("%s %08x %08x %08x %08x\n", op, a, b, c, r);
}
#define BIN(NAME, EXPR)                                                                    \
  static void run_##NAME(void) {                                                           \
    for (size_t i = 0; i < L; i += 8) {                                                    \
      __m256 a = _mm256_loadu_ps((float*) (A + i)), b = _mm256_loadu_ps((float*) (B + i)); \
      __m256 r = (EXPR);                                                                   \
      uint32_t o[8];                                                                       \
      _mm256_storeu_ps((float*) o, r);                                                     \
      for (int j = 0; j < 8; j++) pr(#NAME, A[i + j], B[i + j], 0, o[j]);                  \
    }                                                                                      \
  }
BIN(add_ps, _mm256_add_ps(a, b))
BIN(sub_ps, _mm256_sub_ps(a, b))
BIN(mul_ps, _mm256_mul_ps(a, b))
BIN(div_ps, _mm256_div_ps(a, b))
BIN(or_ps, _mm256_or_ps(a, b))
BIN(andnot_ps, _mm256_andnot_ps(a, b))
BIN(cmp_lt_os, _mm256_cmp_ps(a, b, _CMP_LT_OS))

static void run_blendv_ps(void) {
  for (size_t i = 0; i < L; i += 8) {
    __m256 a = _mm256_loadu_ps((float*) (A + i)), b = _mm256_loadu_ps((float*) (B + i)),
           m = _mm256_loadu_ps((float*) (M + i));
    __m256 r = _mm256_blendv_ps(a, b, m);
    uint32_t o[8];
    _mm256_storeu_ps((float*) o, r);
    for (int j = 0; j < 8; j++) pr("blendv_ps", A[i + j], B[i + j], M[i + j], o[j]);
  }
}

#define SLLI(C)                                                         \
  for (size_t i = 0; i < L; i += 4) {                                   \
    __m128i a = _mm_loadu_si128((const __m128i*) (A + i));              \
    uint32_t o[4];                                                      \
    _mm_storeu_si128((__m128i*) o, _mm_slli_epi32(a, C));               \
    for (int j = 0; j < 4; j++) pr("slli_epi32", A[i + j], C, 0, o[j]); \
  }
static void run_slli_epi32(void) {
  SLLI(0) SLLI(1) SLLI(23) SLLI(31) SLLI(32) SLLI(255)
}

static void run_cast(void) {
  for (size_t i = 0; i < L; i += 4) {
    __m128 a = _mm_loadu_ps((float*) (A + i));
    uint32_t o[4];
    _mm_storeu_si128((__m128i*) o, _mm_castps_si128(a));
    for (int j = 0; j < 4; j++) pr("castps_si", A[i + j], 0, 0, o[j]);
    __m128i c = _mm_loadu_si128((const __m128i*) (A + i));
    _mm_storeu_ps((float*) o, _mm_castsi128_ps(c));
    for (int j = 0; j < 4; j++) pr("castsi_ps", A[i + j], 0, 0, o[j]);
  }
}

// the exact 256-bit shift pipeline of the kernels (cast/extract/slli/insert), compared with the per-lane model
static void run_vs_pipe(void) {
  for (size_t i = 0; i < L; i += 8) {
    __m256 vn = _mm256_loadu_ps((float*) (A + i));
    const __m128 lo = _mm_castsi128_ps(_mm_slli_epi32(_mm_castps_si128(_mm256_castps256_ps128(vn)), 23));
    const __m128 hi = _mm_castsi128_ps(_mm_slli_epi32(_mm_castps_si128(_mm256_extractf128_ps(vn, 1)), 23));
    const __m256 vs = _mm256_insertf128_ps(_mm256_castps128_ps256(lo), hi, 1);
    uint32_t o[8];
    _mm256_storeu_ps((float*) o, vs);
    for (int j = 0; j < 8; j++) pr("vs_pipe", A[i + j], 0, 0, o[j]);
  }
}

int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "rb");
  fseek(f, 0, SEEK_END);
  long bytes = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint32_t* all = malloc(bytes);
  if (fread(all, 1, bytes, f) != (size_t) bytes) return 2;
  fclose(f);
  L = bytes / 12;
  A = all;
  B = all + L;
  M = all + 2 * L;
  run_add_ps(); run_sub_ps(); run_mul_ps(); run_div_ps(); run_or_ps(); run_andnot_ps(); run_cmp_lt_os();
  run_blendv_ps(); run_slli_epi32(); run_cast(); run_vs_pipe();
  return 0;
}
