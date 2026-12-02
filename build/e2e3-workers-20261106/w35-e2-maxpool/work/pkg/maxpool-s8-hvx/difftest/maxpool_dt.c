/* Kernel-level differential test of the maxpool 9p microkernels (original XNNPACK x86 kernel on the host, HVX target of the XNNPACK template under qemu-hexagon).
 * Build: -DKERNEL=<symbol> -DSG=1 (s8) | 0 (u8)   -I <XNNPACK root> -I <XNNPACK root>/src
 * Every case: deterministic pseudo-random pointer table, source bytes, params, output geometry; the kernel runs on an output array pre-filled with a
 * sentinel; the whole output array (written rectangle, padding, guard bytes) is compared with a scalar reference of the model of the proofs
 * (clamp(max over the kernel elements, lo, hi) per channel; pixels written in order, later pixels overwrite earlier ones when output_increment < channels)
 * and hashed.  Prints one line per case (hash) and `TOTAL <cases> BAD <n>`; the text is identical for every correct kernel on every machine. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "src/xnnpack/microparams.h"

#if SG
typedef int8_t elem_t;
typedef struct xnn_s8_minmax_params params_t;
#else
typedef uint8_t elem_t;
typedef struct xnn_u8_minmax_params params_t;
#endif

void KERNEL(size_t output_pixels, size_t kernel_elements, size_t channels, const elem_t** input, size_t input_offset, size_t input_pixel_stride,
            elem_t* output, size_t input_increment, size_t output_increment, const params_t* params);

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return (uint32_t) (rng >> 16);
}

#define SRC_BYTES 6000
#define SLACK 128     /* readable bytes after the source buffer: XNN_EXTRA_BYTES on Hexagon (128) covers the 127 bytes the HVX proofs assume and the 15 bytes of the x86 kernel */

int main(void) {
  unsigned char* src = (unsigned char*) malloc(SRC_BYTES + SLACK);
  for (int i = 0; i < SRC_BYTES + SLACK; i++) src[i] = (unsigned char) rnd();
  long total = 0, bad = 0;
  static const int Ps[] = {1, 2, 3, 5};
  for (int pi = 0; pi < 4; pi++) {
    for (int K = 1; K <= 22; K++) {
      for (int rep = 0; rep < 14; rep++) {
        size_t P = Ps[pi];
        size_t C = 1 + rnd() % 70;
        if (rep == 0) C = 1;
        if (rep == 1) C = 16;
        if (rep == 2) C = 17;
        if (rep == 3) C = 31;
        if (rep == 4) C = 32;
        size_t step = K + rnd() % 5;
        size_t istride = rnd() % 40;
        size_t ioff = rnd() % 8;
        size_t oinc = (rep % 5 == 0) ? C : (rep % 5 == 1 ? C + rnd() % 9 : (rep % 5 == 2 ? 1 + rnd() % C : C + 16));
        size_t nptr = (P - 1) * step + K;
        const elem_t** table = (const elem_t**) malloc(nptr * sizeof(void*));
        size_t maxoff = SRC_BYTES - C - ioff - (P - 1) * istride;
        for (size_t i = 0; i < nptr; i++) table[i] = (const elem_t*) (src + rnd() % maxoff);
        params_t params;
        int a = (int) (rnd() % 256), b = (int) (rnd() % 256);
#if SG
        a -= 128;
        b -= 128;
#endif
        if (rep % 4 == 0 && a > b) { int t = a; a = b; b = t; }
        params.scalar.min = a;
        params.scalar.max = b;
        size_t osz = (P - 1) * oinc + C + 32;
        elem_t* out = (elem_t*) malloc(osz);
        elem_t* ref = (elem_t*) malloc(osz);
        memset(out, 0x5A, osz);
        memset(ref, 0x5A, osz);
        for (size_t p = 0; p < P; p++) {
          for (size_t c = 0; c < C; c++) {
            int r = -1000;
            for (int e = 0; e < K; e++) {
              const elem_t* ptr = (const elem_t*) ((const unsigned char*) table[p * step + e] + ioff + p * istride);
              int x = ptr[c];
              if (x > r) r = x;
            }
            if (r < a) r = a;
            if (r > b) r = b;
            ref[p * oinc + c] = (elem_t) r;
          }
        }
        KERNEL(P, K, C, table, ioff, istride, out, step * sizeof(void*), oinc, &params);
        int ok = memcmp(out, ref, osz) == 0;
        uint64_t h = 1469598103934665603ull;
        for (size_t i = 0; i < osz; i++) h = (h ^ (unsigned char) out[i]) * 1099511628211ull;
        printf("P%zu K%d C%zu step%zu istr%zu ioff%zu oinc%zu lo%d hi%d %016llx\n", P, K, C, step, istride, ioff, oinc, a, b, (unsigned long long) h);
        total++;
        bad += !ok;
        free(table);
        free(out);
        free(ref);
      }
    }
  }
  printf("TOTAL %ld BAD %ld\n", total, bad);
  return bad != 0;
}
