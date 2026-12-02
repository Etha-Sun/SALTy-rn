/* Differential harness for x8-lut ukernels. KERNEL is the function under test.
   Prints one line per case (FNV-1a of the output bytes) so that outputs from different
   ISAs / emulators can be compared textually; also checks against table[input[i]],
   guard bytes before/after the output, and that input and table are unchanged. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

void KERNEL(size_t batch, const uint8_t* input, uint8_t* output, const uint8_t* table);

#define PAD 512
static uint8_t tab[256] __attribute__((aligned(128)));
static uint8_t tabcopy[256];
static uint8_t inbuf[PAD + 8192 + PAD] __attribute__((aligned(128)));
static uint8_t incopy[PAD + 8192 + PAD];
static uint8_t outbuf[PAD + 8192 + PAD] __attribute__((aligned(128)));

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) {
  rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
  return (uint32_t)(rng >> 16);
}
static uint64_t fnv(const uint8_t* p, size_t n) {
  uint64_t h = 1469598103934665603ull;
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 1099511628211ull; }
  return h;
}

static long bad = 0, total = 0;

static void run(const char* tag, size_t batch, size_t in_off, size_t out_off) {
  /* input region: [PAD + in_off, +batch); everything else in inbuf is poison */
  memcpy(incopy, inbuf, sizeof inbuf);
  memcpy(tabcopy, tab, 256);
  memset(outbuf, 0x5A, sizeof outbuf);
  KERNEL(batch, inbuf + PAD + in_off, outbuf + PAD + out_off, tab);
  int ok = 1;
  const uint8_t* x = inbuf + PAD + in_off;
  const uint8_t* y = outbuf + PAD + out_off;
  for (size_t i = 0; i < batch; i++) if (y[i] != tab[x[i]]) ok = 0;
  for (size_t i = 0; i < PAD + out_off; i++) if (outbuf[i] != 0x5A) ok = 0;
  for (size_t i = PAD + out_off + batch; i < sizeof outbuf; i++) if (outbuf[i] != 0x5A) ok = 0;
  if (memcmp(incopy, inbuf, sizeof inbuf) != 0) ok = 0;
  if (memcmp(tabcopy, tab, 256) != 0) ok = 0;
  total++;
  if (!ok) bad++;
  printf("%s %zu %zu %zu %016llx %s\n", tag, batch, in_off, out_off,
         (unsigned long long)fnv(y, batch), ok ? "ok" : "BAD");
}

int main(void) {
  /* 1. random tables, random inputs, all batch sizes 1..1100 */
  for (size_t batch = 1; batch <= 1100; batch++) {
    for (int i = 0; i < 256; i++) tab[i] = (uint8_t)rnd();
    for (size_t i = 0; i < sizeof inbuf; i++) inbuf[i] = (uint8_t)rnd();
    run("rand", batch, batch % 4, (batch / 4) % 4);
  }
  /* 2. larger sizes */
  static const size_t big[] = {1535, 1536, 1537, 2047, 2048, 2049, 4095, 4096, 4097, 8000, 8192};
  for (size_t k = 0; k < sizeof big / sizeof big[0]; k++) {
    for (int i = 0; i < 256; i++) tab[i] = (uint8_t)rnd();
    for (size_t i = 0; i < sizeof inbuf; i++) inbuf[i] = (uint8_t)rnd();
    run("big", big[k], k % 4, (k + 1) % 4);
  }
  /* 3. one-hot-bit tables (256 entries x 8 bits) with all 256 index values as input.
        The ukernels are GF(2)-linear in the table (shuffles, xor, or of disjoint lanes),
        so one-hot tables over all indices are exhaustive for the table argument. */
  for (int k = 0; k < 256; k++) {
    for (int b = 0; b < 8; b++) {
      memset(tab, 0, 256);
      tab[k] = (uint8_t)(1u << b);
      for (size_t i = 0; i < sizeof inbuf; i++) inbuf[i] = (uint8_t)(i + k);
      run("onehot", 256, 0, 0);
    }
  }
  /* 4. identity, reversed, constant tables; all inputs, odd sizes */
  for (int t = 0; t < 4; t++) {
    for (int i = 0; i < 256; i++) tab[i] = t == 0 ? (uint8_t)i : t == 1 ? (uint8_t)(255 - i) : t == 2 ? 0xFF : 0x00;
    for (size_t i = 0; i < sizeof inbuf; i++) inbuf[i] = (uint8_t)i;
    run("fixed", 256, 0, 0);
    run("fixed", 255, 1, 3);
    run("fixed", 129, 2, 1);
    run("fixed", 17, 3, 2);
  }
  printf("TOTAL %ld BAD %ld\n", total, bad);
  return bad != 0;
}
