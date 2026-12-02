// Differential harness for the s8/u8 rmin/rmax/rminmax ukernels (one binary per kernel and ISA).
// Compile with -DKERNEL=<function> -DTYPE=int8_t|uint8_t -DOP=0(rmin)|1(rmax)|2(rminmax) -DSIGNED=1|0.
// Prints one line per case; the driver compares the NEON build, the RVV build and the reference.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void KERNEL(size_t batch, const TYPE* input, TYPE* output, const void* params);

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint32_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (uint32_t)(rng >> 16); }

#if SIGNED
static const int vals[] = {-128, -127, -1, 0, 1, 127};
#else
static const int vals[] = {0, 1, 127, 128, 254, 255};
#endif
#define NV 6

static int ref_min(size_t n, const TYPE* in, int init) { int m = init; for (size_t i = 0; i < n; i++) if ((int)in[i] < m) m = in[i]; return m; }
static int ref_max(size_t n, const TYPE* in, int init) { int m = init; for (size_t i = 0; i < n; i++) if ((int)in[i] > m) m = in[i]; return m; }

static const size_t batches[] = {1, 2, 3, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 130, 191, 255, 256, 257,
                                 258, 383, 384, 385, 511, 512, 513, 514, 767, 768, 769, 1025, 1500};

static int run_case(size_t n, const TYPE* in, int i0, int i1, int pat, int a, int b) {
  TYPE out[2];
  out[0] = (TYPE)i0; out[1] = (TYPE)i1;
  KERNEL(n, in, out, 0);
  int r0, r1 = 0;
#if OP == 0
  r0 = ref_min(n, in, i0);
#elif OP == 1
  r0 = ref_max(n, in, i0);
#else
  r0 = ref_min(n, in, i0); r1 = ref_max(n, in, i1);
#endif
  int o0 = (int)out[0], o1 = (OP == 2) ? (int)out[1] : 0;
  printf("%zu %d %d %d %d %d %d | %d %d | %d %d\n", n, pat, a, b, i0, i1, 0, o0, o1, r0, r1);
  return o0 != r0 || (OP == 2 && o1 != r1);
}

int main(int argc, char** argv) {
  int bad = 0, total = 0;
  size_t maxn = 1600;
  TYPE* in = malloc(maxn + 64);
  for (size_t bi = 0; bi < sizeof(batches) / sizeof(batches[0]); bi++) {
    size_t n = batches[bi];
    // pattern 0: all = a; pattern 1: first = a, rest = b; pattern 2: last = a, rest = b; pattern 3: position n-1-k*? = a
    for (int a = 0; a < NV; a++) for (int b = 0; b < NV; b++) for (int i0 = 0; i0 < NV; i0++) {
      for (int pat = 0; pat < 3; pat++) {
        for (size_t i = 0; i < n; i++) in[i] = (TYPE)vals[b];
        if (pat == 0) for (size_t i = 0; i < n; i++) in[i] = (TYPE)vals[a];
        if (pat == 1) in[0] = (TYPE)vals[a];
        if (pat == 2) in[n - 1] = (TYPE)vals[a];
        bad += run_case(n, in, vals[i0], vals[(i0 + a + 1) % NV], pat, vals[a], vals[b]); total++;
        if (pat == 0 && b > 0) break;
      }
    }
  }
  for (int t = 0; t < 4000; t++) {
    size_t n = 1 + rnd() % 1500;
    for (size_t i = 0; i < n; i++) in[i] = (TYPE)rnd();
    bad += run_case(n, in, (int)(TYPE)rnd(), (int)(TYPE)rnd(), 9, 0, 0); total++;
  }
  fprintf(stderr, "cases=%d mismatches_vs_reference=%d\n", total, bad);
  return 0;
}
