/* Differential harness: runs UK (the unmodified XNNPACK kernel, linked from impl/) on parameter records read
 * from a file. Per record it runs (g1) batch 65536 over all 65536 (a,b) int8 pairs, (g2) batches 1..B with
 * pseudo-random data, (g3) large batches with ragged tails. Input is placed so that exactly round_up(batch,8)
 * bytes are readable (guard page after); output exactly `batch` bytes writable (guard page after, canary before).
 * Writes one 64-bit FNV hash per record to OUT (binary), or, with detail_idx, dumps all outputs of that record
 * to stdout.
 * usage: dt PARAMS OUT [maxbatch] [detail_idx] */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "src/xnnpack/microparams.h"

extern void UK(size_t batch, const int8_t* a, const int8_t* b, int8_t* out, const struct xnn_qs8_add_minmax_params* params);

static uint64_t s;
static uint64_t rnd(void){ s ^= s<<13; s ^= s>>7; s ^= s<<17; return s; }
static uint64_t h;
static void fnv(const uint8_t* p, size_t n){ for(size_t i=0;i<n;i++){ h ^= p[i]; h *= 0x100000001b3ULL; } }

static const size_t PG = 4096;
static uint8_t* arena(size_t n, uint8_t** end_guard){
  size_t len = ((n + PG - 1)/PG)*PG;
  uint8_t* m = mmap(0, len + 2*PG, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) { perror("mmap"); exit(4); }
  mprotect(m + len + PG, PG, PROT_NONE);
  *end_guard = m + len + PG;
  return m;
}
static uint8_t *aend, *bend, *oend; static int8_t* obuf;
static int8_t *aall, *ball;

static void run1(size_t batch, const int8_t* a, const int8_t* b, const struct xnn_qs8_add_minmax_params* p, int dump){
  size_t rd = (batch + 7) & ~(size_t)7;
  int8_t* ap = (int8_t*)(aend - rd); int8_t* bp = (int8_t*)(bend - rd);
  memset(ap, 0x5a, rd); memset(bp, 0xa5, rd);
  memcpy(ap, a, batch); memcpy(bp, b, batch);
  int8_t* op = (int8_t*)(oend - batch);
  int8_t* ob4 = op - 64 < obuf ? obuf : op - 64;
  memset(ob4, 0x77, (size_t)(op - ob4));
  memset(op, 0x33, batch);
  UK(batch, ap, bp, op, p);
  for (const int8_t* q = ob4; q < op; q++) if ((uint8_t)*q != 0x77) { fprintf(stderr, "canary clobbered\n"); exit(5); }
  fnv((const uint8_t*)op, batch);
  if (dump) fwrite(op, 1, batch, stdout);
}

int main(int argc, char** argv){
  if (argc < 3) return 2;
  size_t maxb = argc > 3 ? (size_t)atoi(argv[3]) : 80;
  long detail = argc > 4 ? atol(argv[4]) : -1;
  FILE* f = fopen(argv[1], "rb"); FILE* o = fopen(argv[2], "wb");
  size_t cap = 70000 + 64;
  uint8_t* tmp;
  arena(cap, &aend); arena(cap, &bend); obuf = (int8_t*)arena(cap, &oend);
  (void) tmp;
  aall = malloc(65536); ball = malloc(65536);
  for (int i=0;i<65536;i++){ aall[i] = (int8_t)(i & 255); ball[i] = (int8_t)(i >> 8); }
  int8_t* ra = malloc(70000); int8_t* rb = malloc(70000);
  struct xnn_qs8_add_minmax_params p; long idx = 0;
  const size_t big[] = {65535, 65529, 65528, 65527, 65521, 65505, 65504, 65503, 39999, 4097, 4111, 1000, 33, 47, 63, 65};
  while (fread(&p, sizeof p, 1, f) == 1) {
    if (detail >= 0 && idx != detail) { idx++; continue; }
    h = 0xcbf29ce484222325ULL; s = (uint64_t)idx*0x9E3779B97F4A7C15ULL + 1234567;
    run1(65536, aall, ball, &p, detail >= 0);
    for (size_t b = 1; b <= maxb; b++) {
      for (size_t i=0;i<b;i++){ uint64_t r = rnd(); ra[i] = (int8_t)r; rb[i] = (int8_t)(r>>8); }
      run1(b, ra, rb, &p, detail >= 0);
    }
    for (size_t k=0;k<sizeof big/sizeof big[0];k++){
      size_t b = big[k]; size_t off = (size_t)(rnd() & 0xffff);
      for (size_t i=0;i<b;i++){ size_t j = (off + i) & 0xffff; ra[i] = aall[j]; rb[i] = ball[j]; }
      run1(b, ra, rb, &p, detail >= 0);
    }
    if (detail >= 0) break;
    fwrite(&h, 8, 1, o); idx++;
  }
  fclose(o); return 0;
}
