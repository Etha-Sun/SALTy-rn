/* Differential-test harness for the register-level list functions of contracts/x86/X86Lists.v: the real AVX2/SSE4.1
   intrinsics (gcc -mavx2 -msse4.1, x86-64 host).
   stdin: "<fn> <n_rows>", then n_rows rows of integers (register lanes as unsigned 32-bit, immediates, or signed bytes);
   stdout: one line per row: "<fn> <out lanes as unsigned 32-bit | signed bytes | scalar>". */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static __m256i L8(const uint32_t *p) { return _mm256_loadu_si256((const __m256i *)p); }
static __m128i L4(const uint32_t *p) { return _mm_loadu_si128((const __m128i *)p); }
static __m256 F8(const uint32_t *p) { return _mm256_loadu_ps((const float *)p); }
static void out8(const char *fn, __m256i r) {
  uint32_t o[8];
  _mm256_storeu_si256((__m256i *)o, r);
  printf("%s", fn);
  for (int i = 0; i < 8; i++) printf(" %u", o[i]);
  printf("\n");
}
static void out4(const char *fn, __m128i r) {
  uint32_t o[4];
  _mm_storeu_si128((__m128i *)o, r);
  printf("%s", fn);
  for (int i = 0; i < 4; i++) printf(" %u", o[i]);
  printf("\n");
}
static __m256i C(__m256 x) { return _mm256_castps_si256(x); }

int main(void) {
  char fn[64];
  int n;
  while (scanf("%63s %d", fn, &n) == 2) {
    for (int r = 0; r < n; r++) {
      uint32_t a[8], b[8], m[8];
      int32_t imm = 0;
      int8_t by[16];
      uint32_t s = 0;
      if (!strcmp(fn, "sub_epi32") || !strcmp(fn, "mullo_epi32") || !strcmp(fn, "cmpgt_epi32") || !strcmp(fn, "mul_ps") ||
          !strcmp(fn, "add_ps") || !strcmp(fn, "min_ps") || !strcmp(fn, "max_ps")) {
        for (int i = 0; i < 8; i++) scanf("%u", &a[i]);
        for (int i = 0; i < 8; i++) scanf("%u", &b[i]);
        if (!strcmp(fn, "sub_epi32")) out8(fn, _mm256_sub_epi32(L8(a), L8(b)));
        else if (!strcmp(fn, "mullo_epi32")) out8(fn, _mm256_mullo_epi32(L8(a), L8(b)));
        else if (!strcmp(fn, "cmpgt_epi32")) out8(fn, _mm256_cmpgt_epi32(L8(a), L8(b)));
        else if (!strcmp(fn, "mul_ps")) out8(fn, C(_mm256_mul_ps(F8(a), F8(b))));
        else if (!strcmp(fn, "add_ps")) out8(fn, C(_mm256_add_ps(F8(a), F8(b))));
        else if (!strcmp(fn, "min_ps")) out8(fn, C(_mm256_min_ps(F8(a), F8(b))));
        else out8(fn, C(_mm256_max_ps(F8(a), F8(b))));
      } else if (!strcmp(fn, "blendv_epi8") || !strcmp(fn, "blendv_ps")) {
        for (int i = 0; i < 8; i++) scanf("%u", &a[i]);
        for (int i = 0; i < 8; i++) scanf("%u", &b[i]);
        for (int i = 0; i < 8; i++) scanf("%u", &m[i]);
        if (!strcmp(fn, "blendv_epi8")) out8(fn, _mm256_blendv_epi8(L8(a), L8(b), L8(m)));
        else out8(fn, C(_mm256_blendv_ps(F8(a), F8(b), F8(m))));
      } else if (!strcmp(fn, "cvtepi32_ps") || !strcmp(fn, "cast256") || !strcmp(fn, "castsi256_si128") ||
                 !strcmp(fn, "extracti128")) {
        for (int i = 0; i < 8; i++) scanf("%u", &a[i]);
        if (!strcmp(fn, "cvtepi32_ps")) out8(fn, C(_mm256_cvtepi32_ps(L8(a))));
        else if (!strcmp(fn, "cast256")) out8(fn, C(_mm256_castsi256_ps(L8(a))));
        else if (!strcmp(fn, "castsi256_si128")) out4(fn, _mm256_castsi256_si128(L8(a)));
        else {
          scanf("%d", &imm);
          out4(fn, imm ? _mm256_extracti128_si256(L8(a), 1) : _mm256_extracti128_si256(L8(a), 0));
        }
      } else if (!strcmp(fn, "cvtepi8_epi32")) {
        for (int i = 0; i < 4; i++) scanf("%u", &a[i]);
        out8(fn, _mm256_cvtepi8_epi32(L4(a)));
      } else if (!strcmp(fn, "set1_epi32") || !strcmp(fn, "set1_ps")) {
        scanf("%u", &s);
        if (!strcmp(fn, "set1_epi32")) out8(fn, _mm256_set1_epi32((int)s));
        else { float f; memcpy(&f, &s, 4); out8(fn, C(_mm256_set1_ps(f))); }
      } else if (!strcmp(fn, "setzero")) {
        out8(fn, _mm256_setzero_si256());
      } else if (!strcmp(fn, "packs_epi32") || !strcmp(fn, "packs_epi16")) {
        for (int i = 0; i < 4; i++) scanf("%u", &a[i]);
        for (int i = 0; i < 4; i++) scanf("%u", &b[i]);
        out4(fn, !strcmp(fn, "packs_epi32") ? _mm_packs_epi32(L4(a), L4(b)) : _mm_packs_epi16(L4(a), L4(b)));
      } else if (!strcmp(fn, "srli_epi64") || !strcmp(fn, "srli_epi32") || !strcmp(fn, "extract_epi8")) {
        for (int i = 0; i < 4; i++) scanf("%u", &a[i]);
        scanf("%d", &imm);
        __m128i P = L4(a), R = _mm_setzero_si128();
        if (!strcmp(fn, "extract_epi8")) {
          int v = 0;
          switch (imm) {
#define E(i) case i: v = _mm_extract_epi8(P, i); break;
            E(0) E(1) E(2) E(3) E(4) E(5) E(6) E(7) E(8) E(9) E(10) E(11) E(12) E(13) E(14) E(15)
          }
          printf("%s %d\n", fn, v);
          continue;
        } else if (!strcmp(fn, "srli_epi64")) {
          switch (imm) {
#define S(i) case i: R = _mm_srli_epi64(P, i); break;
            S(0) S(1) S(2) S(3) S(7) S(8) S(15) S(16) S(17) S(24) S(31) S(32) S(33) S(40) S(48) S(56) S(63) S(64) S(65)
            default: R = _mm_setzero_si128();
          }
        } else {
          switch (imm) {
#undef S
#define S(i) case i: R = _mm_srli_epi32(P, i); break;
            S(0) S(1) S(7) S(8) S(15) S(16) S(17) S(24) S(31) S(32) S(33)
            default: R = _mm_setzero_si128();
          }
        }
        out4(fn, R);
      } else if (!strcmp(fn, "loadu_si64") || !strcmp(fn, "loadu_si128")) {
        int len = !strcmp(fn, "loadu_si64") ? 8 : 16;
        for (int i = 0; i < len; i++) { int v; scanf("%d", &v); by[i] = (int8_t)v; }
        out4(fn, len == 8 ? _mm_loadu_si64(by) : _mm_loadu_si128((const __m128i *)by));
      } else if (!strcmp(fn, "storeu_si64") || !strcmp(fn, "storeu_si32") || !strcmp(fn, "storeu_si16")) {
        for (int i = 0; i < 4; i++) scanf("%u", &a[i]);
        int8_t buf[16];
        memset(buf, 0x55, 16);
        int len = !strcmp(fn, "storeu_si64") ? 8 : !strcmp(fn, "storeu_si32") ? 4 : 2;
        if (len == 8) _mm_storeu_si64(buf, L4(a));
        else if (len == 4) _mm_storeu_si32(buf, L4(a));
        else _mm_storeu_si16(buf, L4(a));
        printf("%s", fn);
        for (int i = 0; i < 16; i++) printf(" %d", buf[i]);
        printf("\n");
      } else {
        fprintf(stderr, "unknown fn %s\n", fn);
        return 2;
      }
    }
  }
  return 0;
}
