// Differential harness for x32-unpool kernels. Compiled with -DKERNEL=<symbol>. Output: one text line per case
// "case <id> k=<> c=<> n=<> hash=<fnv64 of guard+Y+guard>"; all kernels must print identical lines for the same <seed>.
// Windows are offsets into one backing buffer Y (equal, partially overlapping, disjoint all occur). Guard pages
// (PROT_NONE) sit right after input, index, the pointer table, and on one side of Y (alternating), so an over-read or
// over-write of the buffers faults.
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "src/xnnpack/unpool.h"

#define XSTR2(x) #x
#define XSTR(x) XSTR2(x)
void KERNEL(size_t, size_t, uint32_t, const uint32_t*, const uint32_t*, uint32_t**);

static uint64_t s = 88172645463325252ULL;
static uint32_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (uint32_t)(s >> 16); }

static size_t PG;
// Allocate nbytes so that the region END is flush with a PROT_NONE page (end_guard) or its START is (start guard).
static void* guarded(size_t nbytes, int at_end, void** base, size_t* total) {
  size_t body = (nbytes + PG - 1) / PG * PG;
  if (body == 0) body = PG;
  size_t tot = body + 2 * PG;
  uint8_t* m = mmap(NULL, tot, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) { perror("mmap"); exit(3); }
  mprotect(m, PG, PROT_NONE);
  mprotect(m + PG + body, PG, PROT_NONE);
  *base = m; *total = tot;
  return at_end ? (void*)(m + PG + body - nbytes) : (void*)(m + PG);
}

static uint64_t fnv(const void* p, size_t n) {
  const uint8_t* b = p; uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 1099511628211ULL; }
  return h;
}

static const uint32_t specials[] = {0u, 1u, 0xFFFFFFFFu, 0x80000000u, 0x7FFFFFFFu, 0x7FC00000u, 0xFF800000u, 0x00000001u, 0xDEADBEEFu, 0x0000FFFFu};

int main(int argc, char** argv) {
  PG = (size_t) sysconf(_SC_PAGESIZE);
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1;
  long ncases = argc > 2 ? atol(argv[2]) : 20000;
  s ^= seed * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < 8; i++) (void) rnd();
  static const size_t cs_fixed[] = {1,2,3,4,5,6,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,383,384,385,511,512,513,767,768,769};
  const size_t ncf = sizeof(cs_fixed) / sizeof(cs_fixed[0]);
  for (long id = 0; id < ncases; id++) {
    size_t k, c; uint32_t fill; int layout;
    uint32_t r1 = rnd(); uint32_t r2 = rnd(); uint32_t r3 = rnd(); uint32_t r4 = rnd();
    k = (r1 % 4 == 0) ? 1 + r2 % 33 : 1 + r2 % 9;
    c = (r3 % 2 == 0) ? cs_fixed[r4 % ncf] : 1 + r4 % 800;
    fill = (r1 % 7 == 0) ? specials[r2 % 10] : rnd();
    layout = (int)(r3 % 5);  // 0,1: random offsets (equal/overlap); 2: disjoint, stride c; 3: disjoint + gap; 4: all windows equal
    size_t extra = (layout == 2) ? 0 : (layout == 3) ? 5 + rnd() % 40 : (size_t)(rnd() % (c + 9));
    size_t stride = c + ((layout == 3) ? extra : 0);
    size_t N = (layout == 2 || layout == 3) ? (k - 1) * stride + c : c + extra;
    if (layout == 4) N = c + (rnd() % 7);
    void *yb, *xb, *ib, *tb; size_t yt, xt, it, tt;
    uint32_t* Y = guarded(N * 4, (int)(id & 1), &yb, &yt);
    uint32_t* X = guarded(c * 4, 1, &xb, &xt);
    uint32_t* I = guarded(c * 4, 1, &ib, &it);
    uint32_t** T = guarded(k * sizeof(void*), 1, &tb, &tt);
    uint8_t* ybody = (uint8_t*) yb + PG; size_t ybody_len = yt - 2 * PG;
    memset(ybody, 0xA5, ybody_len);
    for (size_t i = 0; i < N; i++) Y[i] = rnd();
    for (size_t i = 0; i < c; i++) X[i] = rnd();
    uint32_t idxmode = rnd() % 4;
    for (size_t i = 0; i < c; i++) {
      uint32_t v = rnd();
      I[i] = (idxmode == 0) ? 0 : (idxmode == 1) ? (uint32_t)(k - 1) : (idxmode == 2) ? (uint32_t)(i % k) : v % (uint32_t) k;
    }
    size_t off0 = 0;
    for (size_t j = 0; j < k; j++) {
      size_t off;
      if (layout == 2 || layout == 3) off = j * stride;
      else if (layout == 4) off = off0;
      else off = rnd() % (N - c + 1);
      if (layout == 2 || layout == 3) { /* shuffle later */ }
      T[j] = Y + off;
    }
    if (layout == 2 || layout == 3) {  // shuffle the pointer table (as the XNNPACK tester does)
      for (size_t j = k; j > 1; j--) { size_t q = rnd() % j; uint32_t* t = T[j - 1]; T[j - 1] = T[q]; T[q] = t; }
    }
    uint32_t* Yref = malloc(N * 4 + 4); memcpy(Yref, Y, N * 4);
    uint64_t hx0 = fnv(X, c * 4) ^ (fnv(I, c * 4) * 3);
    for (size_t j = 0; j < k; j++) for (size_t t = 0; t < c; t++) Yref[(size_t)(T[j] - Y) + t] = fill;
    for (size_t t = 0; t < c; t++) Yref[(size_t)(T[I[t]] - Y) + t] = X[t];
    uint32_t* Tcopy[64]; for (size_t j = 0; j < k; j++) Tcopy[j] = T[j];
    KERNEL(k, c, fill, X, I, T);
    int ok = memcmp(Yref, Y, N * 4) == 0;
    int tabok = memcmp(Tcopy, T, k * sizeof(void*)) == 0;
    int slackok = 1;
    {
      const uint8_t* ylo = (const uint8_t*) Y;
      const uint8_t* yhi = (const uint8_t*) (Y + N);
      for (size_t b = 1; b <= 512; b++) {
        if (ylo - b >= ybody && ylo[-(long) b] != 0xA5) slackok = 0;
        if (yhi + b - 1 < ybody + ybody_len && yhi[b - 1] != 0xA5) slackok = 0;
      }
    }
    free(Yref);
    // hash: Y contents, plus input/index/table unchanged is checked by recomputing a second hash of them
    uint64_t h = fnv(Y, N * 4);
    uint64_t hx = fnv(X, c * 4) ^ (fnv(I, c * 4) * 3);
    printf("case %ld k=%zu c=%zu N=%zu hash=%016" PRIx64 " in=%s ref=%s tab=%s slack=%s\n", id, k, c, N, h, hx == hx0 ? "same" : "BAD", ok ? "ok" : "BAD", tabok ? "ok" : "BAD", slackok ? "ok" : "BAD");
    munmap(yb, yt); munmap(xb, xt); munmap(ib, it); munmap(tb, tt);
  }
  return 0;
}
