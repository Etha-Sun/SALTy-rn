// Differential-test harness for the qu8 vprelu / vpreluc / vrpreluc kernels (any ISA).
// Build with -DKERNEL=<symbol> -DKIND=<0 vprelu | 1 vpreluc | 2 vrpreluc>.
// The output is a text log that is compared byte-for-byte across platforms and kernels.
// Mode bit mask is argv[1] (default 31), repetition count is argv[2] (default 2).
//   mode 0: init-like params (xnn_init_qu8_vprelu_scalar_params formulas, uint8 zero points)
//   mode 1: wide int32 zero points (|zp| <= 2^14)         [scalar comparable]
//   mode 2: wild zero points (any int32) and any float multipliers incl. 0/inf/NaN/denormal,
//           output_min/output_max sometimes any int32 (kernel-vs-kernel only)
//   mode 3: exhaustive (a,b) grid, init-like params
//   mode 4: output-range stress: output_min/output_max far outside [0,255] so that vout leaves the
//           uint8 range (exercises the saturating narrow)
// For KIND 1/2 the b operand is a single byte (allocated with exactly one byte, no padding).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "src/xnnpack/microparams.h"

#ifndef XNN_EXTRA_BYTES
#define XNN_EXTRA_BYTES 16
#endif
#ifndef KIND
#define KIND 0
#endif

void KERNEL(size_t batch, const uint8_t* a, const uint8_t* b, uint8_t* out,
            const union xnn_qs8_vprelu_scalar_params* params);

static uint64_t rng_state = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) {
  uint64_t x = rng_state;
  x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
  rng_state = x;
  return x * 0x2545F4914F6CDD1Dull;
}
static float rnd_float01(void) { return (float) (rnd() >> 40) / (float) (1u << 24); }
static float logu(float lo, float hi) {
  // log-uniform-ish value built from powers of two (host independent)
  int e_lo = (int) (lo < 1 ? -10 : 0), e_hi = 10;
  (void) hi;
  int e = e_lo + (int) (rnd() % (uint64_t) (e_hi - e_lo));
  float base = 1.0f;
  while (e > 0) { base *= 2.0f; e--; }
  while (e < 0) { base *= 0.5f; e++; }
  return base * (1.0f + rnd_float01());
}
static uint32_t float_bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float bits_float(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t fnv(const uint8_t* p, size_t n, uint64_t h) {
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 0x100000001B3ull; }
  return h;
}

static void init_like(union xnn_qs8_vprelu_scalar_params* p) {
  float a_scale, b_scale, o_scale, neg;
  do {
    a_scale = logu(0.001f, 1000.f);
    b_scale = logu(0.001f, 1000.f);
    o_scale = logu(0.001f, 1000.f);
    neg = (a_scale * b_scale) / o_scale;
  } while (!(neg >= 0x1.0p-16f && neg < 0x1.0p+8f));
  p->scalar.input_zero_point = (int32_t) (rnd() % 256);
  p->scalar.slope_zero_point = (int32_t) (rnd() % 256);
  p->scalar.output_zero_point = (int32_t) (rnd() % 256);
  p->scalar.negative_multiplier = neg;
  p->scalar.positive_multiplier = a_scale / o_scale;
  p->scalar.rprelu_positive_multiplier = b_scale / o_scale;
  p->scalar.output_min = 0;
  p->scalar.output_max = UINT8_MAX;
}

static float wild_float(void) {
  switch (rnd() % 12) {
    case 0: return 0.0f;
    case 1: return -0.0f;
    case 2: return bits_float(0x7F800000u);          // +inf
    case 3: return bits_float(0x7FC00000u);          // NaN
    case 4: return bits_float(1u);                   // smallest denormal
    case 5: return bits_float(0x7F7FFFFFu);          // FLT_MAX
    case 6: return bits_float(0x00800000u);          // FLT_MIN
    case 7: return bits_float((uint32_t) rnd());     // any bit pattern
    default: return logu(0.001f, 1000.f) * ((rnd() & 1) ? 1.f : -1.f);
  }
}

static void wild_params(union xnn_qs8_vprelu_scalar_params* p) {
  p->scalar.input_zero_point = (int32_t) rnd();
  p->scalar.slope_zero_point = (int32_t) rnd();
  p->scalar.output_zero_point = (int32_t) rnd();
  if (rnd() % 4 == 0) {
    p->scalar.input_zero_point = (int32_t) (rnd() % 256);
    p->scalar.slope_zero_point = (int32_t) (rnd() % 256);
  }
  if (rnd() % 4 == 0) p->scalar.output_zero_point = (int32_t) (rnd() % 256);
  p->scalar.negative_multiplier = wild_float();
  p->scalar.positive_multiplier = wild_float();
  p->scalar.rprelu_positive_multiplier = wild_float();
  p->scalar.output_min = (rnd() % 3 == 0) ? (int32_t) rnd() : 0;
  p->scalar.output_max = (rnd() % 3 == 0) ? (int32_t) rnd() : UINT8_MAX;
}

static void range_params(union xnn_qs8_vprelu_scalar_params* p) {
  init_like(p);
  p->scalar.input_zero_point = (int32_t) (rnd() % 600) - 300;
  p->scalar.slope_zero_point = (int32_t) (rnd() % 600) - 300;
  p->scalar.output_zero_point = (int32_t) (rnd() % 700) - 350;
  p->scalar.output_min = (int32_t) (rnd() % 2001) - 1000;
  p->scalar.output_max = (int32_t) (rnd() % 2001) - 1000;
  if (p->scalar.output_max < p->scalar.output_min) {
    int32_t t = p->scalar.output_min; p->scalar.output_min = p->scalar.output_max; p->scalar.output_max = t;
  }
  // multipliers up to ~2^10 so that clamp bounds are reached from either side
  p->scalar.negative_multiplier = logu(0.001f, 1000.f) * ((rnd() & 1) ? 1.f : -1.f);
  p->scalar.positive_multiplier = logu(0.001f, 1000.f) * ((rnd() & 1) ? 1.f : -1.f);
  p->scalar.rprelu_positive_multiplier = logu(0.001f, 1000.f) * ((rnd() & 1) ? 1.f : -1.f);
}

static int run_case(int mode, size_t batch, const union xnn_qs8_vprelu_scalar_params* p, int grid, uint64_t* total) {
  const size_t guard = 32;
  const size_t blen = (KIND == 0) ? batch + XNN_EXTRA_BYTES : 1;
  uint8_t* abuf = malloc(batch + XNN_EXTRA_BYTES);
  uint8_t* bbuf = malloc(blen);
  uint8_t* obuf = malloc(batch + 2 * guard);
  uint8_t* o2 = malloc(batch + 2 * guard);
  for (size_t i = 0; i < batch; i++) {
    if (grid) { abuf[i] = (uint8_t) (i >> 8); if (KIND == 0) bbuf[i] = (uint8_t) i; continue; }
    uint64_t r = rnd();
    uint8_t av = (uint8_t) r, bv = (uint8_t) (r >> 8);
    switch ((r >> 20) % 8) {
      case 0: av = 0x80; break;
      case 1: av = 0x7f; break;
      case 2: bv = 0x80; break;
      case 3: bv = 0x7f; break;
      case 4: av = 0xff; break;
      case 5: av = 0x00; break;
      default: break;
    }
    abuf[i] = av; if (KIND == 0) bbuf[i] = bv;
  }
  if (KIND != 0) {
    uint64_t r = rnd();
    bbuf[0] = grid ? (uint8_t) (r % 256) : (uint8_t) ((r & 7) == 0 ? 0 : ((r & 7) == 1 ? 255 : (r >> 8)));
  }
  // padding differs between the two runs (kernel must not depend on it)
  memset(abuf + batch, 0x00, XNN_EXTRA_BYTES); if (KIND == 0) memset(bbuf + batch, 0x00, XNN_EXTRA_BYTES);
  memset(obuf, 0xA5, batch + 2 * guard);
  KERNEL(batch, abuf, bbuf, obuf + guard, p);
  memset(abuf + batch, 0xFF, XNN_EXTRA_BYTES); if (KIND == 0) memset(bbuf + batch, 0x7F, XNN_EXTRA_BYTES);
  memset(o2, 0x5A, batch + 2 * guard);
  KERNEL(batch, abuf, bbuf, o2 + guard, p);
  int bad = 0;
  if (memcmp(obuf + guard, o2 + guard, batch) != 0) { bad |= 1; }
  for (size_t i = 0; i < guard; i++) {
    if (obuf[i] != 0xA5 || obuf[guard + batch + i] != 0xA5) bad |= 2;
    if (o2[i] != 0x5A || o2[guard + batch + i] != 0x5A) bad |= 2;
  }
  uint64_t h = fnv(obuf + guard, batch, 0xCBF29CE484222325ull);
  *total ^= h;
  printf("m%d n=%zu zp=%d,%d,%d pm=%08x nm=%08x rpm=%08x min=%d max=%d b0=%d out=%016llx%s\n", mode, batch,
         (int) p->scalar.input_zero_point, (int) p->scalar.slope_zero_point, (int) p->scalar.output_zero_point,
         (unsigned) float_bits(p->scalar.positive_multiplier), (unsigned) float_bits(p->scalar.negative_multiplier),
         (unsigned) float_bits(p->scalar.rprelu_positive_multiplier),
         (int) p->scalar.output_min, (int) p->scalar.output_max, KIND == 0 ? -1 : (int) bbuf[0],
         (unsigned long long) h, bad ? " FAIL" : "");
  free(abuf); free(bbuf); free(obuf); free(o2);
  return bad;
}

int main(int argc, char** argv) {
  int modes = argc > 1 ? atoi(argv[1]) : 31;
  int reps = argc > 2 ? atoi(argv[2]) : 2;
  int fails = 0, ncases = 0;
  uint64_t total = 0;
  static const size_t big[] = {255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025, 2049, 4099};
  for (int mode = 0; mode < 5; mode++) {
    if (!((modes >> mode) & 1)) continue;
    if (mode == 3) {
      for (int k = 0; k < 24; k++) {
        union xnn_qs8_vprelu_scalar_params p; init_like(&p);
        fails += run_case(3, 65536, &p, 1, &total); ncases++;
      }
      continue;
    }
    for (int rep = 0; rep < reps; rep++) {
      for (size_t n = 1; n <= 200 + sizeof(big) / sizeof(big[0]); n++) {
        size_t batch = n <= 200 ? n : big[n - 201];
        union xnn_qs8_vprelu_scalar_params p;
        if (mode == 0) init_like(&p);
        else if (mode == 1) {
          init_like(&p);
          p.scalar.input_zero_point = (int32_t) (rnd() % 32768) - 16384;
          p.scalar.slope_zero_point = (int32_t) (rnd() % 32768) - 16384;
          p.scalar.output_zero_point = (int32_t) (rnd() % 32768) - 16384;
        } else if (mode == 2) wild_params(&p);
        else range_params(&p);
        fails += run_case(mode, batch, &p, 0, &total); ncases++;
      }
    }
  }
  printf("SUMMARY cases=%d fails=%d total=%016llx\n", ncases, fails, (unsigned long long) total);
  return fails != 0;
}
