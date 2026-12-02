/* Differential test of contracts/x86/AvxLists.v against the real x86 AVX instructions (native run).
   Environment: MXCSR RNE, DAZ/FTZ off (the default of a process).
   Each line: TAG numbers... (decimal bit patterns).
   The kernel translation unit is included so that its static load_tail_reduce_minmax_f32 and the wrapper functions of
   src/xnnpack/simd/f32-avx.h (xnn_max_f32, xnn_loadu_f32, xnn_set1_f32, xnn_reduce_max_f32) are the original code. */
#include <immintrin.h>
#include <stddef.h>
#include "pool.h"
#include KERNEL_SOURCE

static __m256 v8(const uint32_t* a) { return _mm256_castsi256_ps(_mm256_loadu_si256((const __m256i*)a)); }
static __m128 v4(const uint32_t* a) { return _mm_castsi128_ps(_mm_loadu_si128((const __m128i*)a)); }
static void s8(__m256 v, uint32_t* o) { _mm256_storeu_si256((__m256i*)o, _mm256_castps_si256(v)); }
static void s4(__m128 v, uint32_t* o) { _mm_storeu_si128((__m128i*)o, _mm_castps_si128(v)); }
static uint32_t bf(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }
static void pr8(const uint32_t* a) { for (int k = 0; k < 8; k++) printf(" %u", a[k]); }
static void pr4(const uint32_t* a) { for (int k = 0; k < 4; k++) printf(" %u", a[k]); }

int main(void) {
  uint32_t a[8], b[8], o[8], A[16];
  for (int it = 0; it < 4000; it++) {
    for (int k = 0; k < 8; k++) { a[k] = pick(); b[k] = pick(); }
    s8(xnn_max_f32(v8(a), v8(b)), o);
    printf("MAX256"); pr8(a); pr8(b); pr8(o); printf("\n");
  }
  for (int it = 0; it < 2000; it++) {
    for (int k = 0; k < 8; k++) { a[k] = pick(); b[k] = pick(); }
    s4(_mm_max_ps(v4(a), v4(b)), o);
    printf("MAX128"); pr4(a); pr4(b); pr4(o); printf("\n");
    s4(_mm_max_ss(v4(a), v4(b)), o);
    printf("MAXSS"); pr4(a); pr4(b); pr4(o); printf("\n");
  }
  for (int it = 0; it < 500; it++) {
    for (int k = 0; k < 8; k++) { a[k] = pick(); b[k] = pick(); }
    s4(_mm_movehl_ps(v4(a), v4(b)), o);
    printf("MOVEHL"); pr4(a); pr4(b); pr4(o); printf("\n");
    s4(_mm_movehdup_ps(v4(a)), o);
    printf("MOVEHDUP"); pr4(a); pr4(o); printf("\n");
    s4(_mm256_castps256_ps128(v8(a)), o);
    printf("CAST"); pr8(a); pr4(o); printf("\n");
    s4(_mm256_extractf128_ps(v8(a), 1), o);
    printf("EXTHI"); pr8(a); pr4(o); printf("\n");
    printf("CVTSS"); pr4(a); printf(" %u\n", bf(_mm_cvtss_f32(v4(a))));
    printf("SET1 %u", a[0]); { __m256 r = xnn_set1_f32(*(const float*)&a[0]); s8(r, o); } pr8(o); printf("\n");
  }
  for (int it = 0; it < 1000; it++) {
    for (int k = 0; k < 16; k++) A[k] = pick();
    int idx = (int)(rnd() % 9);
    s8(xnn_loadu_f32((const float*)A + idx), o);
    printf("LOADU %d", idx); for (int k = 0; k < 16; k++) printf(" %u", A[k]); pr8(o); printf("\n");
  }
  for (int it = 0; it < 2000; it++) {
    for (int k = 0; k < 8; k++) a[k] = pick();
    printf("REDUCE"); pr8(a); printf(" %u\n", bf(xnn_reduce_max_f32(v8(a))));
  }
  for (int it = 0; it < 4000; it++) {
    for (int k = 0; k < 8; k++) a[k] = pick();
    for (int k = 0; k < 16; k++) A[k] = pick();
    int cnt = (int)(rnd() % 8), pos = (int)(rnd() % 9);
    float mx = 0;
    load_tail_reduce_minmax_f32(&mx, v8(a), (const float*)A + pos, (size_t)cnt);
    printf("TAIL"); pr8(a); printf(" %d %d", pos, cnt); for (int k = 0; k < 16; k++) printf(" %u", A[k]);
    printf(" %u\n", bf(mx));
  }
  return 0;
}
