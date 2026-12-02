/* Differential driver for f32-vmulcaddc-minmax kernels (rows x channels, packed weights with tile 4).
 * Deterministic: the same inputs are generated on every platform. Writes binary records:
 *   header (8 x u32): rows, channels_in_floats, input_stride_bytes, output_stride_bytes, min_bits, max_bits, nwords, tag
 *   then nwords u32 of the whole output buffer (gaps keep their initial pattern).
 * usage: driver <out-file> <mode>   mode: valid | nanbounds
 * compile with -DKERNEL=<symbol of the kernel under test>
 */
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "src/xnnpack/microparams.h"

void KERNEL(size_t rows, size_t channels, const float* input, size_t input_stride, const float* weights,
            float* output, size_t output_stride, const struct xnn_f32_minmax_params* params);

static uint64_t rng_state = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) {
  uint64_t x = rng_state;
  x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
  rng_state = x;
  return (uint32_t) ((x * 0x2545F4914F6CDD1Dull) >> 32);
}

static const uint32_t SPECIAL[] = {
  0x00000000u, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x40000000u, 0x7f800000u, 0xff800000u,
  0x7fc00000u, 0xffc00000u, 0x7fa00001u, 0xffa00001u, 0x00000001u, 0x80000001u, 0x007fffffu,
  0x00800000u, 0x7f7fffffu, 0xff7fffffu, 0x3f000000u, 0x42c80000u, 0xc2c80000u};
#define NSPECIAL (sizeof(SPECIAL) / sizeof(SPECIAL[0]))
/* non-NaN bounds */
static const uint32_t BOUNDS[] = {
  0xff800000u, 0xc2c80000u, 0xbf800000u, 0xbf000000u, 0x80000000u, 0x00000000u, 0x00000001u, 0x3e800000u,
  0x3f800000u, 0x40c00000u, 0x42c80000u, 0x7f800000u, 0x80000001u, 0x007fffffu, 0x7f7fffffu, 0xff7fffffu};
#define NBOUNDS (sizeof(BOUNDS) / sizeof(BOUNDS[0]))
static const uint32_t NANS[] = {0x7fc00000u, 0xffc00000u, 0x7fa00001u, 0xffa00001u, 0x7fc12345u};
#define NNANS (sizeof(NANS) / sizeof(NANS[0]))

static uint32_t rand_val(void) {
  uint32_t r = rnd();
  if ((r & 7) < 3) return SPECIAL[(r >> 3) % NSPECIAL];
  uint32_t sign = (r >> 8) & 1 ? 0x80000000u : 0;
  uint32_t expo, man = rnd() & 0x7fffffu;
  uint32_t k = (r >> 9) & 7;
  if (k == 0) expo = rnd() % 255;  /* anything finite, may be denormal-adjacent */
  else expo = 110 + rnd() % 35;
  return sign | (expo << 23) | man;
}
static uint32_t rand_garbage(int nanheavy) {
  uint32_t r = rnd();
  if (nanheavy || (r & 3) == 0) return NANS[(r >> 2) % NNANS];
  return rand_val();
}
static float bf(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t fb(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static FILE* fout;
static int exitcode = 0;

static void run_case(size_t rows, size_t cf, size_t is_bytes, size_t os_bytes, uint32_t lo, uint32_t hi, uint32_t tag,
                     const uint32_t* xs, const uint32_t* ss, const uint32_t* bs, int nanheavy_garbage) {
  /* xs, ss, bs: per (row,channel) / per channel data, or NULL for random. */
  size_t ntiles = (cf + 3) / 4;
  size_t wwords = 8 * ntiles;
  uint32_t* wbuf = (uint32_t*) aligned_alloc(64, ((wwords * 4 + 63) / 64) * 64);
  for (size_t t = 0; t < ntiles; t++) {
    for (size_t k = 0; k < 4; k++) {
      size_t j = t * 4 + k;
      if (j < cf) {
        wbuf[t * 8 + k] = ss ? ss[j] : rand_val();
        wbuf[t * 8 + 4 + k] = bs ? bs[j] : rand_val();
      } else {
        wbuf[t * 8 + k] = rand_garbage(nanheavy_garbage);
        wbuf[t * 8 + 4 + k] = rand_garbage(nanheavy_garbage);
      }
    }
  }
  size_t in_bytes = (rows - 1) * is_bytes + 16 * ((cf * 4 + 15) / 16);
  size_t in_words = in_bytes / 4 + 8;
  uint32_t* ibase = (uint32_t*) aligned_alloc(64, ((in_words * 4 + 64 + 63) / 64) * 64);
  uint32_t* ibuf = ibase + (rnd() & 3); /* 4-byte aligned, not necessarily 16-byte aligned */
  for (size_t i = 0; i < in_words; i++) ibuf[i] = rand_garbage(nanheavy_garbage);
  for (size_t r = 0; r < rows; r++)
    for (size_t j = 0; j < cf; j++) ibuf[(r * is_bytes) / 4 + j] = xs ? xs[j] : rand_val();
  size_t out_words = (rows - 1) * os_bytes / 4 + cf + 8;
  uint32_t* obuf = (uint32_t*) aligned_alloc(64, ((out_words * 4 + 63) / 64) * 64);
  for (size_t i = 0; i < out_words; i++) obuf[i] = 0xA5A50000u ^ (uint32_t) i;
  struct xnn_f32_minmax_params params;
  params.scalar.min = bf(lo);
  params.scalar.max = bf(hi);
  KERNEL(rows, cf * 4, (const float*) ibuf, is_bytes, (const float*) wbuf, (float*) obuf, os_bytes, &params);
  uint32_t hdr[8] = {(uint32_t) rows, (uint32_t) cf, (uint32_t) is_bytes, (uint32_t) os_bytes, lo, hi,
                     (uint32_t) out_words, tag};
  fwrite(hdr, 4, 8, fout);
  fwrite(obuf, 4, out_words, fout);
  free(wbuf); free(ibase); free(obuf);
}

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  fout = fopen(argv[1], "wb");
  if (!fout) return 3;
  int nanmode = strcmp(argv[2], "nanbounds") == 0;
  uint32_t tag = 0;
  /* 1. random shapes */
  static const size_t CF_EXTRA[] = {47, 64, 65, 100, 129};
  for (size_t rows = 1; rows <= 7; rows++) {
    for (size_t idx = 0; idx < 40 + sizeof(CF_EXTRA) / sizeof(CF_EXTRA[0]); idx++) {
      size_t cf = idx < 40 ? idx + 1 : CF_EXTRA[idx - 40];
      for (int cfg = 0; cfg < 4; cfg++) {
        size_t is_b, os_b;
        if (cfg == 0) { is_b = cf * 4; os_b = cf * 4; }
        else if (cfg == 1) { is_b = cf * 4 + 4 * (rnd() % 10); os_b = cf * 4 + 4 * (rnd() % 10); }
        else if (cfg == 2) { is_b = 0; os_b = cf * 4 + 4 * (rnd() % 3); }
        else { is_b = 4 * (rnd() % (cf + 2)); os_b = cf * 4 + 16 * (rnd() % 4); }
        for (int rep = 0; rep < 3; rep++) {
          uint32_t lo, hi;
          if (nanmode) {
            uint32_t k = rnd() % 3;
            lo = (k != 1) ? NANS[rnd() % NNANS] : BOUNDS[rnd() % NBOUNDS];
            hi = (k != 0) ? NANS[rnd() % NNANS] : BOUNDS[rnd() % NBOUNDS];
          } else {
            lo = BOUNDS[rnd() % NBOUNDS]; hi = BOUNDS[rnd() % NBOUNDS];
            if (rep == 2) { lo = rand_val(); hi = rand_val(); if ((lo & 0x7f800000u) == 0x7f800000u && (lo & 0x7fffff)) lo = 0;
                            if ((hi & 0x7f800000u) == 0x7f800000u && (hi & 0x7fffff)) hi = 0x7f800000u; }
          }
          run_case(rows, cf, is_b, os_b, lo, hi, tag++, NULL, NULL, NULL, rep == 1);
        }
      }
    }
  }
  /* 2. exhaustive special-value sweep: every (x, scale, bias) triple of SPECIAL in one call (one channel each),
   *    for every bounds pair of the bound pool (16x16 pairs; NaN mode: bounds with NaN). */
  {
    size_t n = NSPECIAL * NSPECIAL * NSPECIAL;
    uint32_t* xs = (uint32_t*) malloc(4 * n);
    uint32_t* ss = (uint32_t*) malloc(4 * n);
    uint32_t* bs = (uint32_t*) malloc(4 * n);
    size_t j = 0;
    for (size_t a = 0; a < NSPECIAL; a++)
      for (size_t b = 0; b < NSPECIAL; b++)
        for (size_t c = 0; c < NSPECIAL; c++, j++) { xs[j] = SPECIAL[a]; ss[j] = SPECIAL[b]; bs[j] = SPECIAL[c]; }
    for (size_t l = 0; l < NBOUNDS + NNANS; l++)
      for (size_t h = 0; h < NBOUNDS + NNANS; h++) {
        uint32_t lo = l < NBOUNDS ? BOUNDS[l] : NANS[l - NBOUNDS];
        uint32_t hi = h < NBOUNDS ? BOUNDS[h] : NANS[h - NBOUNDS];
        int lo_nan = l >= NBOUNDS, hi_nan = h >= NBOUNDS;
        if (nanmode != (lo_nan || hi_nan)) continue;
        run_case(1, n, n * 4, n * 4, lo, hi, tag++, xs, ss, bs, 0);
        run_case(2, n, n * 4, n * 4, lo, hi, tag++, xs, ss, bs, 0);
      }
    free(xs); free(ss); free(bs);
  }
  fclose(fout);
  return exitcode;
}
