/* Execute the frozen originals by inclusion, without rewriting their text.
 * Protocol is emitted by run.py; every data value is a binary32 hex word.
 * Bounds/rows are actual float objects; memcpy avoids type-punning UB.
 */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

#if defined(TEST_NEON)
#include <arm_neon.h>
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
#define XNN_OOB_READS
#include "../variants/f32-maxpool.A_fixed-neon.c"
#define KERNEL test_neon
#elif defined(TEST_RVV)
#include "../impl/f32-maxpool.Bopt-rvv.c"
#define KERNEL test_rvv
#else
#error Select TEST_NEON or TEST_RVV
#endif

static uint32_t bits(const float *p) {
  uint32_t x;
  memcpy(&x, p, sizeof x);
  return x;
}
static void put(float *p, uint32_t x) { memcpy(p, &x, sizeof x); }
static void *allocate(size_t n, size_t s) {
  void *p = calloc(n, s);
  if (!p) exit(5);
  return p;
}

int main(void) {
#if defined(TEST_NEON)
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  if (fpcr != 0) return 6;
#else
  unsigned frm;
  __asm__ volatile("csrr %0, frm" : "=r"(frm));
  if (frm != 0) return 6;
#endif
  char id[128];
  while (scanf("%127s", id) == 1) {
    size_t pixels, k, c, nr, nw, nt, offset, stride, inc, outinc, aliasoff;
    int aliasrow;
    uint32_t lo, hi;
    if (scanf("%zu %zu %zu %zu %zu %zu %zu %zu %zu %zu %d %zu %" SCNx32 " %" SCNx32,
        &pixels, &k, &c, &nr, &nw, &nt, &offset, &stride, &inc, &outinc,
        &aliasrow, &aliasoff, &lo, &hi) != 14) return 2;
    if (!pixels || !c || !nr || !nw || !nt || nr > 4096 || nw > 8192 ||
        nt > 8192 || pixels > 32 || c > 4096 || (offset | stride | outinc) % 4 ||
        inc % sizeof(void*) || aliasrow < -1 || aliasrow >= (int)nr) return 3;
    float *data = allocate(nr * nw, sizeof(float));
    float *before = allocate(nr * nw, sizeof(float));
    const float **table = allocate(nt, sizeof(*table));
    const float **table_before = allocate(nt, sizeof(*table));
    for (size_t t = 0; t < nt; ++t) {
      size_t r;
      if (scanf("%zu", &r) != 1 || r >= nr) return 3;
      table[t] = data + r * nw;
    }
    for (size_t t = 0; t < nr * nw; ++t) {
      uint32_t x;
      if (scanf("%" SCNx32, &x) != 1) return 2;
      put(data + t, x);
    }
    size_t outwords = 32 + (pixels - 1) * (outinc / 4) + c;
    float *separate = allocate(outwords, sizeof(float));
    for (size_t t = 0; t < outwords; ++t) put(separate + t, UINT32_C(0x4badcafe));
    float *output = aliasrow < 0 ? separate + 16 : data + (size_t)aliasrow * nw + aliasoff;
    if (aliasrow >= 0 && aliasoff + (pixels - 1) * (outinc / 4) + c > nw) return 3;
    unsigned char *data_written = allocate(nr * nw, 1);
    unsigned char *out_written = allocate(outwords, 1);
    for (size_t p = 0; p < pixels; ++p) {
      size_t start = p * inc / sizeof(void*);
      if (start + (k ? k : 1) > nt ||
          (offset + p * stride) / 4 + ((c + 3) & ~(size_t)3) > nw) return 3;
      for (size_t j = 0; j < c; ++j) {
        if (aliasrow < 0) out_written[16 + p * (outinc / 4) + j] = 1;
        else data_written[(size_t)aliasrow * nw + aliasoff + p * (outinc / 4) + j] = 1;
      }
    }
    memcpy(before, data, nr * nw * sizeof(float));
    memcpy(table_before, table, nt * sizeof(*table));
    struct xnn_f32_minmax_params params;
    put(&params.scalar.min, lo);
    put(&params.scalar.max, hi);
    KERNEL(pixels, k, c, table, offset, stride, output, inc, outinc, &params);
    int frame_ok = 1;
    for (size_t t = 0; t < nr * nw; ++t)
      if (!data_written[t] && bits(data + t) != bits(before + t)) frame_ok = 0;
    for (size_t t = 0; t < outwords; ++t)
      if (!out_written[t] && bits(separate + t) != UINT32_C(0x4badcafe)) frame_ok = 0;
    int table_ok = memcmp(table, table_before, nt * sizeof(*table)) == 0;
    printf("{\"id\":\"%s\",\"bits\":[", id);
    for (size_t p = 0; p < pixels; ++p)
      for (size_t j = 0; j < c; ++j)
        printf("%s\"%08" PRIx32 "\"", p || j ? "," : "", bits(output + p * (outinc / 4) + j));
    printf("],\"frame_ok\":%s,\"table_ok\":%s}\n", frame_ok ? "true" : "false", table_ok ? "true" : "false");
    free(data); free(before); free(table); free(table_before); free(separate);
    free(data_written); free(out_written);
    if (!frame_ok || !table_ok) return 4;
  }
  return ferror(stdin) ? 2 : 0;
}
