/* Differential test of the x86 (AVX2) intrinsic contracts of contracts/x86 against the real instructions (native).
   One record per line: TAG followed by decimal integers.  Float values are 32-bit patterns.  Deterministic (fixed PRNG seed). */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t st = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) {
  st ^= st << 13; st ^= st >> 7; st ^= st << 17;
  return (uint32_t)(st >> 16);
}

/* interesting 32-bit patterns (as floats and as integers) */
static const uint32_t SPECIAL[] = {
  0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x007fffffu, 0x807fffffu, 0x00800000u, 0x80800000u,
  0x3f800000u, 0xbf800000u, 0x40000000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u, 0x7fc00000u,
  0xffc00000u, 0x7f800001u, 0xff800001u, 0x7fffffffu, 0xffffffffu, 0x7fa5a5a5u, 0x3f000000u, 0x4b000000u,
  0x4b800000u, 0xcb000000u, 0x7fffff80u, 0x80000000u, 0x7fffffffu, 0x00000100u, 0x0000ffffu, 0xffff0000u};
#define NSPEC (sizeof(SPECIAL) / sizeof(SPECIAL[0]))

static uint32_t any32(void) {
  uint32_t k = rnd() % 8;
  if (k == 0) return SPECIAL[rnd() % NSPEC];
  if (k == 1) return (uint32_t)((int32_t)(rnd() % 513) - 256);
  if (k == 2) return (uint32_t)((int32_t)(rnd() % 2001) - 1000) * 1000u;
  if (k == 3) return rnd() & 0xff;
  return rnd() ^ (rnd() << 16);
}

/* float operands for the multiplications: mostly finite values over the whole exponent range (any32 yields mostly NaN patterns
   for negative integers), with specials and NaNs mixed in */
static uint32_t anyf(void) {
  uint32_t k = rnd() % 10;
  if (k == 0) return SPECIAL[rnd() % NSPEC];
  if (k == 9) return any32();
  static const uint32_t EX[] = {0, 1, 2, 3, 126, 127, 128, 129, 253, 254};
  uint32_t e = (k == 1 || k == 2) ? EX[rnd() % 10] : rnd() % 255;
  uint32_t m = (rnd() % 4 == 0) ? (rnd() % 2 ? 0 : 0x7fffff) : (rnd() & 0x7fffff);
  return ((rnd() & 1) << 31) | (e << 23) | m;
}

static void pr(const char *tag) { printf("%s", tag); }
static void pu(uint32_t x) { printf(" %u", x); }
static void nl(void) { printf("\n"); }

int main(void) {
  const int N = 6000;
  for (int c = 0; c < N; c++) {
    /* SET1E: _mm256_set1_epi32(int v) */
    int32_t v = (int32_t)any32();
    __m256i a = _mm256_set1_epi32(v);
    uint32_t o8[8];
    memcpy(o8, &a, 32);
    pr("SET1E"); printf(" %d", v); for (int j = 0; j < 8; j++) pu(o8[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t w = any32();
    float f; memcpy(&f, &w, 4);
    __m256 a = _mm256_set1_ps(f);
    uint32_t o8[8];
    memcpy(o8, &a, 32);
    pr("SET1P"); pu(w); for (int j = 0; j < 8; j++) pu(o8[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    /* LOADL: _mm_loadl_epi64 from int8 array at offset i */
    int8_t T[24];
    for (int j = 0; j < 24; j++) T[j] = (int8_t)(rnd() % 4 == 0 ? (rnd() % 2 ? 127 : -128) : rnd());
    int i = (int)(rnd() % 17);
    __m128i r = _mm_loadl_epi64((const __m128i_u *)(T + i));
    uint32_t o4[4];
    memcpy(o4, &r, 16);
    pr("LOADL"); pu(i); for (int j = 0; j < 24; j++) printf(" %d", T[j]); for (int j = 0; j < 4; j++) pu(o4[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    /* CVT8: _mm256_cvtepi8_epi32(__m128i): the low 8 bytes (lanes 0,1) matter; lanes 2,3 random to test they are ignored */
    uint32_t x[4] = {any32(), any32(), any32(), any32()};
    __m128i a;
    memcpy(&a, x, 16);
    __m256i r = _mm256_cvtepi8_epi32(a);
    uint32_t o8[8];
    memcpy(o8, &r, 32);
    pr("CVT8"); for (int j = 0; j < 4; j++) pu(x[j]); for (int j = 0; j < 8; j++) pu(o8[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t x[8];
    for (int j = 0; j < 8; j++) x[j] = any32();
    __m256i a;
    memcpy(&a, x, 32);
    __m256 r = _mm256_cvtepi32_ps(a);
    uint32_t o8[8];
    memcpy(o8, &r, 32);
    pr("CVTPS"); for (int j = 0; j < 8; j++) pu(x[j]); for (int j = 0; j < 8; j++) pu(o8[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t x[8], y[8];
    for (int j = 0; j < 8; j++) { x[j] = any32(); y[j] = any32(); }
    __m256i a, b;
    memcpy(&a, x, 32); memcpy(&b, y, 32);
    __m256i r = _mm256_sub_epi32(a, b);
    uint32_t o8[8];
    memcpy(o8, &r, 32);
    pr("SUB"); for (int j = 0; j < 8; j++) pu(x[j]); for (int j = 0; j < 8; j++) pu(y[j]); for (int j = 0; j < 8; j++) pu(o8[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t x[8], y[8];
    for (int j = 0; j < 8; j++) { x[j] = anyf(); y[j] = anyf(); }
    __m256 a, b;
    memcpy(&a, x, 32); memcpy(&b, y, 32);
    __m256 r = _mm256_mul_ps(a, b);
    uint32_t o8[8];
    memcpy(o8, &r, 32);
    pr("MUL"); for (int j = 0; j < 8; j++) pu(x[j]); for (int j = 0; j < 8; j++) pu(y[j]); for (int j = 0; j < 8; j++) pu(o8[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t x[8];
    for (int j = 0; j < 8; j++) x[j] = any32();
    __m256 a;
    memcpy(&a, x, 32);
    __m128 lo = _mm256_castps256_ps128(a);
    __m128 hi = _mm256_extractf128_ps(a, 1);
    uint32_t ol[4], oh[4];
    memcpy(ol, &lo, 16); memcpy(oh, &hi, 16);
    pr("CAST"); for (int j = 0; j < 8; j++) pu(x[j]); for (int j = 0; j < 4; j++) pu(ol[j]); nl();
    pr("EXTR"); for (int j = 0; j < 8; j++) pu(x[j]); for (int j = 0; j < 4; j++) pu(oh[j]); nl();
    /* STORE256 */
    float buf[8];
    _mm256_storeu_ps(buf, a);
    uint32_t sb[8];
    memcpy(sb, buf, 32);
    pr("ST256"); for (int j = 0; j < 8; j++) pu(x[j]); for (int j = 0; j < 8; j++) pu(sb[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t x[4], y[4];
    for (int j = 0; j < 4; j++) { x[j] = any32(); y[j] = any32(); }
    __m128 a, b;
    memcpy(&a, x, 16); memcpy(&b, y, 16);
    __m128 r = _mm_movehl_ps(a, b);
    uint32_t o4[4];
    memcpy(o4, &r, 16);
    pr("MOVEHL"); for (int j = 0; j < 4; j++) pu(x[j]); for (int j = 0; j < 4; j++) pu(y[j]); for (int j = 0; j < 4; j++) pu(o4[j]); nl();
    float b4[4] = {0, 0, 0, 0};
    _mm_storeu_ps(b4, a);
    uint32_t s4[4];
    memcpy(s4, b4, 16);
    pr("ST128"); for (int j = 0; j < 4; j++) pu(x[j]); for (int j = 0; j < 4; j++) pu(s4[j]); nl();
    /* storel_pi: stores the low 2 floats; the neighbours must stay untouched (marker 0xDEADBEEF) */
    uint32_t m4[4] = {0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu};
    _mm_storel_pi((__m64 *)m4, a);
    pr("STL"); for (int j = 0; j < 4; j++) pu(x[j]); for (int j = 0; j < 4; j++) pu(m4[j]); nl();
    uint32_t n4[4] = {0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu};
    _mm_store_ss((float *)n4, a);
    pr("STSS"); for (int j = 0; j < 4; j++) pu(x[j]); for (int j = 0; j < 4; j++) pu(n4[j]); nl();
  }
  return 0;
}
