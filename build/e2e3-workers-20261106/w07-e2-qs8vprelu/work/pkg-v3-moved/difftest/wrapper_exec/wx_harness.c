/* Executes the rule tool's lowered kernel (with the tool's own pointer-form wrapper header, bodies included) against the
 * original kernel on random inputs, and compares the output bytes (and that nothing is written past `batch`).
 * Build twice, with -DORIG=<renamed original kernel> -DLOW=<renamed lowered kernel>.
 * usage: wx_harness <cases> <seed>      prints "cases N failures F" (exit 1 if F != 0). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "src/xnnpack/microparams.h"

void ORIG(size_t batch, const int8_t* a, const int8_t* b, int8_t* out, const union xnn_qs8_vprelu_scalar_params* params);
void LOW(size_t batch, const int8_t* a, const int8_t* b, int8_t* out, const union xnn_qs8_vprelu_scalar_params* params);

static uint64_t st = 88172645463325252ull;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static float bits_float(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static const uint32_t SPECIAL_F[] = {0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000,
                                     0x7fc00001, 0x7f800001, 0x00000001, 0x007fffff, 0x80000001, 0x00800000, 0x7f7fffff, 0xff7fffff,
                                     0x4b400000, 0x3f000000, 0x40490fdb, 0x3c23d70a, 0x3dcccccd, 0x40000000};
static float rf(void) {
  uint64_t k = rnd() % 10;
  if (k < 4) return bits_float(SPECIAL_F[rnd() % (sizeof SPECIAL_F / sizeof SPECIAL_F[0])]);
  if (k < 6) return bits_float((uint32_t) (rnd() & 0x80000000u) | (uint32_t) (0x70 + rnd() % 0x10) << 23 | (uint32_t) (rnd() & 0x7fffff));
  return bits_float((uint32_t) rnd());
}
static int32_t ri8(void) { return (int32_t) (rnd() % 256) - 128; }
static int32_t ri32(void) { return (int32_t) (uint32_t) rnd(); }
/* the three int32 range conjuncts of the spec (condition C-010): mn - zpo, mx - zpo, 0x4B400000 - zpo fit in int32 */
static int ok_range(int32_t mn, int32_t mx, int32_t zpo) {
  int64_t a = (int64_t) mn - zpo, b = (int64_t) mx - zpo, c = (int64_t) 1262485504 - zpo;
  return a >= INT32_MIN && a <= INT32_MAX && b >= INT32_MIN && b <= INT32_MAX && c >= INT32_MIN && c <= INT32_MAX;
}

int main(int argc, char** argv) {
  long cases = argc > 1 ? atol(argv[1]) : 1000;
  if (argc > 2) st ^= (uint64_t) atol(argv[2]) * 0x9E3779B97F4A7C15ull;
  long fails = 0;
  for (long c = 0; c < cases; c++) {
    size_t batch = 1 + (c < 300 ? (size_t) c : rnd() % 200);
    union xnn_qs8_vprelu_scalar_params p;
    int wide = rnd() % 4 == 0;
    do {
      p.scalar.input_zero_point = wide ? ri32() : ri8();
      p.scalar.slope_zero_point = wide ? ri32() : ri8();
      p.scalar.output_zero_point = wide ? ri32() : ri8();
      p.scalar.output_min = wide && rnd() % 2 ? ri32() : ri8();
      p.scalar.output_max = wide && rnd() % 2 ? ri32() : ri8();
    } while (!ok_range(p.scalar.output_min, p.scalar.output_max, p.scalar.output_zero_point));
    p.scalar.positive_multiplier = rf();
    p.scalar.rprelu_positive_multiplier = rf();
    p.scalar.negative_multiplier = rf();
    int8_t* a = malloc(batch + 16);
    int8_t* b = malloc(batch + 16);
    int8_t* o1 = malloc(batch + 16);
    int8_t* o2 = malloc(batch + 16);
    for (size_t i = 0; i < batch + 16; i++) {
      a[i] = (int8_t) rnd();
      b[i] = (int8_t) rnd();
      o1[i] = o2[i] = (int8_t) 0x5a;
    }
    ORIG(batch, a, b, o1, &p);
    LOW(batch, a, b, o2, &p);
    if (memcmp(o1, o2, batch + 16) != 0) {
      if (fails < 5) printf("FAIL case %ld batch %zu\n", c, batch);
      fails++;
    }
    for (size_t i = batch; i < batch + 16; i++)
      if (o1[i] != (int8_t) 0x5a) { fails++; printf("original wrote past batch\n"); break; }
    free(a); free(b); free(o1); free(o2);
  }
  printf("cases %ld failures %ld\n", cases, fails);
  return fails != 0;
}
