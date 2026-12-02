/* Hardware side of the differential test: reads model.txt (cases produced by the Coq driver), recomputes the
   outputs with the REAL x86 intrinsics and prints "name in... | out..." in the same format. */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef struct { const char *name; int nin; } Fn;
static const Fn fns[] = {
  {"xor", 2}, {"sub8", 2}, {"subs8", 2}, {"set1_8", 1}, {"srli64", 2}, {"srli32x2", 2}, {"ext8", 3},
  {"pshufb128", 4}, {"pshufb256", 8}, {"ldw", 49}, {"bytes", 1}, {"w2", 2}, {"w4", 4},
  {"bcast", 2}, {"cast", 4}, {"unpackhi", 4},
  {"xor_l256", 8}, {"xor_l128", 4}, {"sub8_l256", 8}, {"sub8_l128", 4}, {"subs8_l256", 8}, {"subs8_l128", 4},
  {"set1_l", 1}, {"srli64_l", 3}, {"srli32_l", 3},
};

/* outputs: either u64 words (flag 'w'), or bytes (flag 'b'); "BAD" printed if an internal consistency check fails */
static u64 out[64];
static int nout, bad[64];
static void W(u64 v) { bad[nout] = 0; out[nout++] = v; }
static void BADW(void) { bad[nout] = 1; out[nout++] = 0; }

/* word extraction from vectors */
static void collapse2(void) { if (bad[0] == 0 && bad[1] == 0 && out[0] == out[1]) nout = 1; else { nout = 1; bad[0] = 1; } }
static void w128(__m128i v, u64 *o) { _mm_storeu_si128((__m128i *)o, v); }
static void w256(__m256i v, u64 *o) { _mm256_storeu_si256((__m256i *)o, v); }
/* a 128-bit result built from identical input words must have identical words; a 256-bit one 4 identical words */
static void emit128same(__m128i v) { u64 o[2]; w128(v, o); if (o[0] == o[1]) W(o[0]); else BADW(); }
static void emit256same(__m256i v) { u64 o[4]; w256(v, o); if (o[0] == o[1] && o[0] == o[2] && o[0] == o[3]) W(o[0]); else BADW(); }

#define R4(M, b) M(b) M(b + 1) M(b + 2) M(b + 3)
#define R16(M, b) R4(M, b) R4(M, b + 4) R4(M, b + 8) R4(M, b + 12)
#define R64(M, b) R16(M, b) R16(M, b + 16) R16(M, b + 32) R16(M, b + 48)

static void do_srli64(u64 a, int n) {
  __m128i v = _mm_set_epi64x((long long)a, (long long)a), r = v;
  switch (n) {
#define C(k) case k: r = _mm_srli_epi64(v, k); break;
    R64(C, 0)
#undef C
  }
  emit128same(r);
}
static void do_srli32(u64 a, int n) {
  __m128i v = _mm_set_epi64x((long long)a, (long long)a), r = v;
  switch (n) {
#define C(k) case k: r = _mm_srli_epi32(v, k); break;
    R16(C, 0) R16(C, 16)
#undef C
  }
  emit128same(r);
}
static void do_ext8(u64 lo, u64 hi, int imm) {
  __m128i v = _mm_set_epi64x((long long)hi, (long long)lo);
  int r = -1;
  switch (imm) {
#define C(k) case k: r = _mm_extract_epi8(v, k); break;
    R16(C, 0)
#undef C
  }
  W((u64)(unsigned)r); /* _mm_extract_epi8 returns int, zero-extended 0..255 */
}

static u64 parse(const char *t) { return t[0] == '-' ? (u64)strtoll(t, NULL, 10) : strtoull(t, NULL, 10); }

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror("model.txt"); return 2; }
  static char line[1 << 16];
  while (fgets(line, sizeof line, f)) {
    char *toks[128]; int nt = 0;
    for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) toks[nt++] = p;
    const char *name = toks[0]; int nin = 0;
    for (size_t i = 0; i < sizeof fns / sizeof *fns; i++) if (!strcmp(name, fns[i].name)) nin = fns[i].nin;
    if (!nin) { fprintf(stderr, "unknown fn %s\n", name); return 2; }
    u64 x[64]; for (int i = 0; i < nin; i++) x[i] = parse(toks[1 + i]);
    nout = 0;
    if (!strcmp(name, "xor")) {
      __m128i a = _mm_set_epi64x(x[0], x[0]), b = _mm_set_epi64x(x[1], x[1]);
      emit128same(_mm_xor_si128(a, b));
      emit256same(_mm256_xor_si256(_mm256_set1_epi64x(x[0]), _mm256_set1_epi64x(x[1])));
      collapse2();
    } else if (!strcmp(name, "sub8")) {
      emit128same(_mm_sub_epi8(_mm_set_epi64x(x[0], x[0]), _mm_set_epi64x(x[1], x[1])));
      emit256same(_mm256_sub_epi8(_mm256_set1_epi64x(x[0]), _mm256_set1_epi64x(x[1])));
      collapse2();
    } else if (!strcmp(name, "subs8")) {
      emit128same(_mm_subs_epi8(_mm_set_epi64x(x[0], x[0]), _mm_set_epi64x(x[1], x[1])));
      emit256same(_mm256_subs_epi8(_mm256_set1_epi64x(x[0]), _mm256_set1_epi64x(x[1])));
      collapse2();
    } else if (!strcmp(name, "set1_8")) {
      long long v = (long long)x[0];
      char c = (char)v;
      emit256same(_mm256_set1_epi8(c));
      emit128same(_mm_set1_epi8(c));
      collapse2();
    } else if (!strcmp(name, "srli64")) do_srli64(x[0], (int)x[1]);
    else if (!strcmp(name, "srli32x2")) do_srli32(x[0], (int)x[1]);
    else if (!strcmp(name, "ext8")) do_ext8(x[0], x[1], (int)x[2]);
    else if (!strcmp(name, "pshufb128")) {
      /* table = bytes of lo then hi; index vector words b0,b1 */
      __m128i t = _mm_set_epi64x(x[1], x[0]), b = _mm_set_epi64x(x[3], x[2]);
      u64 o[2]; w128(_mm_shuffle_epi8(t, b), o); W(o[0]); W(o[1]);
    } else if (!strcmp(name, "pshufb256")) {
      /* _mm256_shuffle_epi8 shuffles within each 128-bit lane: lane0 table (lo0,hi0), lane1 table (lo1,hi1) */
      __m256i t = _mm256_set_epi64x(x[3], x[2], x[1], x[0]), b = _mm256_set_epi64x(x[7], x[6], x[5], x[4]);
      u64 o[4]; w256(_mm256_shuffle_epi8(t, b), o); W(o[0]); W(o[1]); W(o[2]); W(o[3]);
    } else if (!strcmp(name, "ldw")) {
      /* L = 48 bytes (little-endian, in an arbitrarily aligned buffer), i = x[48]; words at L[i + 8j], j = 0..3 */
      unsigned char buf[48 + 3] __attribute__((aligned(16)));
      unsigned char *L = buf + 1; /* deliberately misaligned */
      for (int k = 0; k < 48; k++) L[k] = (unsigned char)x[k];
      int i = (int)x[48];
      u64 o[4], p[2], q[2];
      w256(_mm256_loadu_si256((const __m256i *)(L + i)), o);
      w128(_mm_loadu_si128((const __m128i *)(L + i)), p);
      w128(_mm_loadu_si128((const __m128i *)(L + i + 16)), q);
      for (int k = 0; k < 4; k++) W(o[k]);
      W(p[0]); W(p[1]); W(q[0]); W(q[1]);
    } else if (!strcmp(name, "bytes")) {
      /* x0 = low word of a vector (high word = ~x0); bytes via storel_epi64 (8), storeu_si32 (4), storeu_si16 (2) */
      __m128i v = _mm_set_epi64x((long long)~x[0], (long long)x[0]);
      unsigned char b8[16], b4[16], b2[16];
      memset(b8, 0xAA, 16); memset(b4, 0xAA, 16); memset(b2, 0xAA, 16);
      _mm_storel_epi64((__m128i *)b8, v);
      _mm_storeu_si32(b4, v);
      _mm_storeu_si16(b2, v);
      for (int k = 0; k < 8; k++) W(b8[k]);
      for (int k = 0; k < 4; k++) W(b4[k]);
      for (int k = 0; k < 2; k++) W(b2[k]);
      for (int k = 8; k < 16; k++) if (b8[k] != 0xAA) bad[0] = 1;   /* store wrote past its width */
      for (int k = 4; k < 16; k++) if (b4[k] != 0xAA) bad[0] = 1;
      for (int k = 2; k < 16; k++) if (b2[k] != 0xAA) bad[0] = 1;
    } else if (!strcmp(name, "w2")) {
      unsigned char b[16]; _mm_storeu_si128((__m128i *)b, _mm_set_epi64x((long long)x[1], (long long)x[0]));
      for (int k = 0; k < 16; k++) W(b[k]);
    } else if (!strcmp(name, "w4")) {
      unsigned char b[32];
      _mm256_storeu_si256((__m256i *)b, _mm256_set_epi64x((long long)x[3], (long long)x[2], (long long)x[1], (long long)x[0]));
      for (int k = 0; k < 32; k++) W(b[k]);
    } else if (!strcmp(name, "bcast")) {
      /* _mm256_broadcastsi128_si256(a) -> [a0,a1,a0,a1] */
      u64 o[4]; w256(_mm256_broadcastsi128_si256(_mm_set_epi64x((long long)x[1], (long long)x[0])), o);
      for (int k = 0; k < 4; k++) W(o[k]);
    } else if (!strcmp(name, "cast")) {
      /* _mm256_castsi256_si128(a) -> [a0,a1] */
      u64 o[2]; w128(_mm256_castsi256_si128(_mm256_set_epi64x((long long)x[3], (long long)x[2], (long long)x[1], (long long)x[0])), o);
      W(o[0]); W(o[1]);
    } else if (!strcmp(name, "unpackhi")) {
      /* _mm_unpackhi_epi64(a, b) -> [a1,b1] */
      u64 o[2]; w128(_mm_unpackhi_epi64(_mm_set_epi64x((long long)x[1], (long long)x[0]), _mm_set_epi64x((long long)x[3], (long long)x[2])), o);
      W(o[0]); W(o[1]);
    } else if (!strcmp(name, "xor_l256") || !strcmp(name, "sub8_l256") || !strcmp(name, "subs8_l256")) {
      __m256i a = _mm256_set_epi64x(x[3], x[2], x[1], x[0]), b = _mm256_set_epi64x(x[7], x[6], x[5], x[4]), r;
      if (name[0] == 'x') r = _mm256_xor_si256(a, b);
      else if (name[3] == '8') r = _mm256_sub_epi8(a, b);
      else r = _mm256_subs_epi8(a, b);
      u64 o[4]; w256(r, o); for (int k = 0; k < 4; k++) W(o[k]);
    } else if (!strcmp(name, "xor_l128") || !strcmp(name, "sub8_l128") || !strcmp(name, "subs8_l128")) {
      __m128i a = _mm_set_epi64x(x[1], x[0]), b = _mm_set_epi64x(x[3], x[2]), r;
      if (name[0] == 'x') r = _mm_xor_si128(a, b);
      else if (name[3] == '8') r = _mm_sub_epi8(a, b);
      else r = _mm_subs_epi8(a, b);
      u64 o[2]; w128(r, o); W(o[0]); W(o[1]);
    } else if (!strcmp(name, "set1_l")) {
      u64 o[4]; w256(_mm256_set1_epi8((char)(long long)x[0]), o); for (int k = 0; k < 4; k++) W(o[k]);
    } else if (!strcmp(name, "srli64_l") || !strcmp(name, "srli32_l")) {
      __m128i v = _mm_set_epi64x((long long)x[1], (long long)x[0]), r = v;
      int n = (int)x[2];
      if (name[4] == '6') {
        switch (n) {
#define C(k) case k: r = _mm_srli_epi64(v, k); break;
          R64(C, 0)
#undef C
        }
      } else {
        switch (n) {
#define C(k) case k: r = _mm_srli_epi32(v, k); break;
          R16(C, 0) R16(C, 16)
#undef C
        }
      }
      u64 o[2]; w128(r, o); W(o[0]); W(o[1]);
    }
    printf("%s", name);
    for (int i = 0; i < nin; i++) printf(" %s", toks[1 + i]);
    printf(" |");
    for (int k = 0; k < nout; k++) {
      if (bad[k]) printf(" BAD");
      else if (!strcmp(name, "set1_8") || !strcmp(name, "xor") || 0) printf(" %llu", (unsigned long long)out[k]);
      else printf(" %llu", (unsigned long long)out[k]);
    }
    printf("\n");
  }
  return 0;
}
