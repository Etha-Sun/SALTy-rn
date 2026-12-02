/* Executes the original, byte-preserved kernel through an include. No SIMD
 * emulation or replacement intrinsic/helper definitions are used.
 * stdin: H W start end top C hs cs lo_bits hi_bits, then image, zero row,
 * packed weights, all floats represented by hexadecimal binary32 bits.
 * hs/cs are in float cells here and converted to bytes at the call.
 */
#define _GNU_SOURCE
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"

#ifdef TEST_NEON
#include <arm_neon.h>
#include "../impl/f32-conv-hwc2chw.A-neon.c"
#define RUN_KERNEL test_neon
#else
#include "../impl/f32-conv-hwc2chw.Bopt-rvv.c"
#define RUN_KERNEL test_rvv
#endif

#define CHECK(e) do { if (!(e)) { fprintf(stderr, "CHECK failed at line %d: %s\n", __LINE__, #e); abort(); } } while (0)

enum { PAD = 128 };
static const uint32_t SENTINEL = 0x42f60000u;

static float from_bits(uint32_t b) {
  float x;
  memcpy(&x, &b, sizeof x);
  return x;
}
static uint32_t to_bits(float x) {
  uint32_t b;
  memcpy(&b, &x, sizeof b);
  return b;
}
static float* buffer(size_t n, uint32_t value) {
  float* p = malloc((n + 2 * PAD) * sizeof(float));
  CHECK(p != NULL);
  for (size_t i = 0; i < n + 2 * PAD; i++) p[i] = from_bits(value);
  return p + PAD;
}
static uint64_t digest(const float* p, size_t n) {
  uint64_t h = UINT64_C(1469598103934665603);
  for (size_t i = 0; i < n; i++) h = (h ^ to_bits(p[i])) * UINT64_C(1099511628211);
  return h;
}
static void read_bits(float* p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    uint32_t b;
    CHECK(scanf("%" SCNx32, &b) == 1);
    p[i] = from_bits(b);
  }
}

static int stream(void) {
  size_t h, w, start, end, top, c, hs, cs;
  uint32_t lo, hi;
  while (scanf("%zu %zu %zu %zu %zu %zu %zu %zu %" SCNx32 " %" SCNx32,
               &h, &w, &start, &end, &top, &c, &hs, &cs, &lo, &hi) == 10) {
    CHECK(h > 0 && w > 0 && w < 4096 && h < 256 && c > 0 && c < 256);
    CHECK(top <= 1 && start < end && end <= (h + 1) / 2);
    CHECK(hs >= (w + 1) / 2 && cs >= end * hs);
    const size_t ni = h * w * 3, nz = w * 3, nw = 112 * ((c + 3) / 4), no = c * cs;
    float* input = buffer(ni, 0);
    float* zero = buffer(nz, 0);
    float* weights = buffer(nw, 0);
    float* output = buffer(no, SENTINEL);
    read_bits(input, ni);
    read_bits(zero, nz);
    read_bits(weights, nw);
    uint64_t di = digest(input - PAD, ni + 2 * PAD);
    uint64_t dz = digest(zero - PAD, nz + 2 * PAD);
    uint64_t dw = digest(weights - PAD, nw + 2 * PAD);
    struct xnn_f32_minmax_params params;
    memset(&params, 0, sizeof params);
    params.scalar.min = from_bits(lo);
    params.scalar.max = from_bits(hi);
    RUN_KERNEL(h, w, start, end, input, zero, weights, output, top, c,
               hs * sizeof(float), cs * sizeof(float), &params);
    CHECK(di == digest(input - PAD, ni + 2 * PAD));
    CHECK(dz == digest(zero - PAD, nz + 2 * PAD));
    CHECK(dw == digest(weights - PAD, nw + 2 * PAD));
    CHECK(to_bits(params.scalar.min) == lo && to_bits(params.scalar.max) == hi);
    for (size_t j = 0; j < PAD; j++) {
      CHECK(to_bits(output[(ptrdiff_t)j - PAD]) == SENTINEL);
      CHECK(to_bits(output[no + j]) == SENTINEL);
    }
    for (size_t j = 0; j < no; j++) {
      printf("%08" PRIx32 "%c", to_bits(output[j]), j + 1 == no ? '\n' : ' ');
    }
    free(input - PAD); free(zero - PAD); free(weights - PAD); free(output - PAD);
  }
  return 0;
}

int main(int argc, char** argv) {
  CHECK(fegetround() == FE_TONEAREST);
#ifdef TEST_NEON
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  CHECK(fpcr == 0);
#else
  unsigned long frm;
  __asm__ volatile("csrr %0, frm" : "=r"(frm));
  CHECK(frm == 0);
#endif
  CHECK(argc == 1);
  return stream();
}
