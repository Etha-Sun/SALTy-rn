/* Differential-test harness of the SSE intrinsic contract library (shim/x86/SseLanes.v) against the real instructions.
 * Prints the observed behaviour of _mm_add_ps, _mm_sub_ps, _mm_mul_ps, _mm_unpacklo_ps, _mm_movelh_ps, _mm_movehl_ps,
 * _mm_loadu_ps, _mm_loadl_pi, _mm_storeu_ps, _mm_storel_pi, _mm_store_ss. Line format: KIND hdr... | group | group ...
 * (every number is a 32-bit pattern or a small integer).
 * usage: sse_dt <seed> [mxcsr]    (default MXCSR 0x1f80 = all exceptions masked, RNE, DAZ/FTZ off; the value is set and read back)
 * build: gcc -O1 -msse2 -mno-fma -ffp-contract=off sse_dt.c -o sse_dt */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng_state;
static uint32_t rnd(void) {
  rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
  return (uint32_t)(rng_state >> 16);
}
static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static const uint32_t POOL[] = {
  0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
  0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7fa00000, 0x7fc12345, 0x34000000, 0x33800000,
  0x33800001, 0x3f800001, 0x3f7fffff, 0x40000000, 0x40400000, 0x3effffff, 0x3f000000, 0x4b000000, 0x4b800000, 0x7f000000,
  0x00ffffff, 0x01000000, 0x3dcccccd, 0x3e99999a, 0xc0490fdb, 0x42f6e979, 0x0000ffff, 0x7e800000};
#define NPOOL ((int)(sizeof(POOL) / sizeof(POOL[0])))

static uint32_t rand_bits(int mode) {
  switch (mode % 7) {
    case 0: return rnd();
    case 1: return ((rnd() & 0x80000000u) | ((uint32_t)(120 + rnd() % 16) << 23) | (rnd() & 0x7fffffu));
    case 2: return ((rnd() & 0x80000000u) | (rnd() & 0x7fffffu));
    case 3: return ((rnd() & 0x80000000u) | ((uint32_t)(240 + rnd() % 15) << 23) | (rnd() & 0x7fffffu));
    case 4: return ((rnd() & 0x80000000u) | ((uint32_t)(rnd() % 40) << 23) | (rnd() & 0x7fffffu));
    case 5: return POOL[rnd() % NPOOL] ^ (rnd() % 3 == 0 ? 1u << (rnd() % 23) : 0);
    default: return POOL[rnd() % NPOOL];
  }
}

static void print4(const uint32_t *v) { printf(" %u %u %u %u", v[0], v[1], v[2], v[3]); }
static void putv(__m128 x, uint32_t *out) { _mm_storeu_ps((float *)out, x); }
static __m128 getv(const uint32_t *v) { return _mm_loadu_ps((const float *)v); }

typedef __m128 (*binop_t)(__m128, __m128);
static __m128 op_add(__m128 a, __m128 b) { return _mm_add_ps(a, b); }
static __m128 op_sub(__m128 a, __m128 b) { return _mm_sub_ps(a, b); }
static __m128 op_mul(__m128 a, __m128 b) { return _mm_mul_ps(a, b); }
static __m128 op_unpacklo(__m128 a, __m128 b) { return _mm_unpacklo_ps(a, b); }
static __m128 op_movelh(__m128 a, __m128 b) { return _mm_movelh_ps(a, b); }
static __m128 op_movehl(__m128 a, __m128 b) { return _mm_movehl_ps(a, b); }

static void binary(const char *name, binop_t f, int nrand, int shuffle_op) {
  uint32_t a[4], b[4], r[4];
  /* every ordered pool pair in every lane position (the other lanes random) */
  for (int i = 0; i < NPOOL; i++)
    for (int j = 0; j < NPOOL; j++)
      for (int lane = 0; lane < 4; lane++) {
        for (int k = 0; k < 4; k++) { a[k] = rand_bits(rnd()); b[k] = rand_bits(rnd()); }
        a[lane] = POOL[i]; b[lane] = POOL[j];
        putv(f(getv(a), getv(b)), r);
        printf("%s |", name); print4(a); printf(" |"); print4(b); printf(" |"); print4(r); printf("\n");
      }
  for (int n = 0; n < nrand; n++) {
    for (int k = 0; k < 4; k++) { int m = rnd(); a[k] = rand_bits(m); b[k] = rand_bits(m >> 3); }
    if (n % 5 == 0) for (int k = 0; k < 4; k++) b[k] = a[k] ^ (1u << (rnd() % 8));   /* near cancellation */
    putv(f(getv(a), getv(b)), r);
    printf("%s |", name); print4(a); printf(" |"); print4(b); printf(" |"); print4(r); printf("\n");
  }
  (void)shuffle_op;
}

#define NF 12
int main(int argc, char **argv) {
  rng_state = 0x9e3779b97f4a7c15ull ^ (argc > 1 ? strtoull(argv[1], 0, 10) * 0x2545f4914f6cdd1dull : 0);
  if (!rng_state) rng_state = 1;
  unsigned csr = argc > 2 ? (unsigned)strtoul(argv[2], 0, 0) : 0x1f80u;
  _mm_setcsr(csr);
  printf("MXCSR %u\n", _mm_getcsr());
  binary("ADD", op_add, 4000, 0);
  binary("SUB", op_sub, 4000, 0);
  binary("MUL", op_mul, 4000, 0);
  binary("UNPACKLO", op_unpacklo, 1500, 1);
  binary("MOVELH", op_movelh, 1500, 1);
  binary("MOVEHL", op_movehl, 1500, 1);
  uint32_t F[NF], r[4], a[4], buf[NF], before[NF];
  /* loadu: window of NF floats, loads at every offset 0..NF-4 */
  for (int n = 0; n < 4000; n++) {
    for (int i = 0; i < NF; i++) F[i] = rand_bits(rnd());
    int k = n % (NF - 3);
    putv(_mm_loadu_ps((const float *)(F + k)), r);
    printf("LOADU %d |", k);
    for (int i = 0; i < NF; i++) printf(" %u", F[i]);
    printf(" |"); print4(r); printf("\n");
  }
  /* loadl_pi: lanes 0,1 from w[0], w[1]; 2,3 from a */
  for (int n = 0; n < 4000; n++) {
    uint32_t w[4];
    for (int i = 0; i < 4; i++) { a[i] = rand_bits(rnd()); w[i] = rand_bits(rnd()); }
    putv(_mm_loadl_pi(getv(a), (const __m64 *)w), r);
    printf("LOADL |"); print4(a); printf(" |"); print4(w); printf(" |"); print4(r); printf("\n");
  }
  /* stores into a guarded buffer at every offset: report the whole buffer before and after */
  for (int kind = 0; kind < 3; kind++) {
    const char *nm = kind == 0 ? "STOREU" : kind == 1 ? "STOREL" : "STORESS";
    int w = kind == 0 ? 4 : kind == 1 ? 2 : 1;
    for (int n = 0; n < 4000; n++) {
      for (int i = 0; i < 4; i++) a[i] = rand_bits(rnd());
      for (int i = 0; i < NF; i++) before[i] = buf[i] = rand_bits(rnd());
      int s = n % (NF - w + 1);
      if (kind == 0) _mm_storeu_ps((float *)(buf + s), getv(a));
      else if (kind == 1) _mm_storel_pi((__m64 *)(buf + s), getv(a));
      else _mm_store_ss((float *)(buf + s), getv(a));
      printf("%s %d |", nm, s); print4(a); printf(" |");
      for (int i = 0; i < NF; i++) printf(" %u", before[i]);
      printf(" |");
      for (int i = 0; i < NF; i++) printf(" %u", buf[i]);
      printf("\n");
    }
  }
  return 0;
}
