/* Differential harness for xnn_s8_rmax_ukernel__* (one binary per kernel and ISA). Compile with -DKERNEL=<function>.
 * Every case prints one line  "n pat a b init | out"  on stdout; the driver (proof/lib/cexgate.py) compares the NEON build
 * with the RVV build line by line.  The scalar reference (max of init and all input bytes) is only used for the summary line
 * on stderr:  cases=<N> mismatches_vs_reference=<M>.
 * The batches contain k*VLMAX + r (r > 0) for VLEN = 128, 256, 512 (e8m8: VLMAX = VLEN), which is where the original RVV kernel
 * merges a short last block into a tail-agnostic accumulator. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void KERNEL(size_t batch, const int8_t* input, int8_t* output, const void* params);

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint32_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (uint32_t)(rng >> 16); }

static const int vals[] = {-128, -127, -5, -1, 0, 1, 127};
#define NV 7

static const size_t batches[] = {1, 2, 3, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 130, 131, 191, 255, 256, 257, 258,
                                 259, 383, 384, 385, 511, 512, 513, 514, 515, 767, 768, 769, 1025, 1500};

static int bad = 0, total = 0;

static void run_case(size_t n, const int8_t* in, int pat, int a, int b, int init) {
  int8_t out = (int8_t)init;
  KERNEL(n, in, &out, 0);
  int ref = init;
  for (size_t i = 0; i < n; i++) if ((int)in[i] > ref) ref = in[i];
  printf("%zu %d %d %d %d | %d\n", n, pat, a, b, init, (int)out);
  bad += (int)out != ref;
  total++;
}

int main(void) {
  int8_t* in = malloc(1600 + 64);
  for (size_t bi = 0; bi < sizeof(batches) / sizeof(batches[0]); bi++) {
    size_t n = batches[bi];
    for (int a = 0; a < NV; a++) for (int b = 0; b < NV; b++) for (int i0 = 0; i0 < NV; i0++) {
      for (int pat = 0; pat < 3; pat++) {   /* 0: all a;  1: in[0] = a, rest b;  2: in[n-1] = a, rest b */
        if (pat == 0 && b > 0) break;
        for (size_t i = 0; i < n; i++) in[i] = (int8_t)vals[pat == 0 ? a : b];
        if (pat == 1) in[0] = (int8_t)vals[a];
        if (pat == 2) in[n - 1] = (int8_t)vals[a];
        run_case(n, in, pat, vals[a], vals[b], vals[i0]);
      }
    }
  }
  for (int t = 0; t < 3000; t++) {
    size_t n = 1 + rnd() % 1500;
    for (size_t i = 0; i < n; i++) in[i] = (int8_t)rnd();
    run_case(n, in, 9, 0, 0, (int)(int8_t)rnd());
  }
  fprintf(stderr, "cases=%d mismatches_vs_reference=%d\n", total, bad);
  return 0;
}
