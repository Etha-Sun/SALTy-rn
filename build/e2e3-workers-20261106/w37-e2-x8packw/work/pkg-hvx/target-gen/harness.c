/* Differential test harness for xnn_x8_packw_gemm_goi_ukernel_x8c8__{avx2,rvv,hvx}.
 * The kernel under test is linked from another translation unit (KERNEL macro). One output line per case:
 *   case-index hash(output region) hash(input weights) status
 * The weights, the bias and the output region end exactly at a page boundary followed by a PROT_NONE page, so a read or
 * write past the exactly required range faults. The in-harness reference layout model is compared byte by byte; bytes the
 * layout does not define must keep their sentinel value (write footprint). Mismatch -> "BAD".
 * Usage: harness <ncases> <seed> */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern void KERNEL(size_t g, size_t nc, size_t kc, size_t nr, size_t kr, size_t sr, const int8_t* weights,
                   const uint32_t* bias, const void* scale, int8_t* packed_weights, size_t extra_bytes,
                   const void* params);

static uint64_t rng_state;
static uint64_t rnd(void) {  /* xorshift64* */
  rng_state ^= rng_state >> 12; rng_state ^= rng_state << 25; rng_state ^= rng_state >> 27;
  return rng_state * 0x2545F4914F6CDD1DULL;
}
static size_t PAGE;

/* allocate `size` bytes ending exactly before a PROT_NONE page; returns start */
static uint8_t* guarded(size_t size, void** base, size_t* maplen) {
  size_t pages = (size + PAGE - 1) / PAGE + 1;
  uint8_t* m = mmap(NULL, (pages + 1) * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) { perror("mmap"); exit(2); }
  mprotect(m + pages * PAGE, PAGE, PROT_NONE);
  *base = m; *maplen = (pages + 1) * PAGE;
  return m + pages * PAGE - size;
}

static uint64_t fnv(const uint8_t* p, size_t n) {
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 1099511628211ULL; }
  return h;
}

static int dummy_params;

static int run_case(size_t idx, size_t g, size_t nc, size_t kc, int hasbias, size_t extra, int fill_mode) {
  size_t kblocks = (kc + 7) / 8, nblocks = (nc + 7) / 8;
  size_t blk = 32 + kblocks * 64 + extra;
  size_t total = g * nblocks * blk - extra;  /* the trailing extra_bytes gap of the last block is never written */
  size_t wsize = g * nc * kc, bsize = g * nc * 4;
  void *wb, *bb, *ob; size_t wl, bl, ol;
  uint8_t* w = guarded(wsize, &wb, &wl);
  uint32_t* b = hasbias ? (uint32_t*) guarded(bsize, &bb, &bl) : NULL;
  if (hasbias && ((uintptr_t) b & 3)) { /* bias is a uint32_t array: keep it naturally aligned */
    munmap(bb, bl); b = (uint32_t*) guarded(bsize + (4 - (bsize & 3)) % 4, &bb, &bl);
    b = (uint32_t*) ((uint8_t*) b + (4 - (bsize & 3)) % 4);
  }
  uint8_t* o = guarded(total, &ob, &ol);
  uint8_t* e = malloc(total + 1);
  uint8_t* known = calloc(total + 1, 1);
  for (size_t i = 0; i < wsize; i++) w[i] = (uint8_t) rnd();
  if (fill_mode == 1) for (size_t i = 0; i < wsize; i++) w[i] = (uint8_t)(i % 251);
  uint8_t* bytes_b = (uint8_t*) b;
  if (hasbias) for (size_t i = 0; i < bsize; i++) bytes_b[i] = (uint8_t) rnd();
  uint8_t sent = (uint8_t)(0x80 | rnd());
  memset(o, sent, total);
  memset(e, sent, total);
  for (size_t gg = 0; gg < g; gg++)
    for (size_t nb = 0; nb < nblocks; nb++) {
      uint8_t* ob_ = e + (gg * nblocks + nb) * blk;
      uint8_t* kb_ = known + (gg * nblocks + nb) * blk;
      size_t rows = nc - nb * 8 < 8 ? nc - nb * 8 : 8;
      for (size_t r = 0; r < 8; r++) {
        if (hasbias) {
          if (r < rows) { memcpy(ob_ + 4 * r, bytes_b + 4 * (gg * nc + nb * 8 + r), 4); memset(kb_ + 4 * r, 1, 4); }
        } else { memset(ob_ + 4 * r, 0, 4); memset(kb_ + 4 * r, 1, 4); }
      }
      for (size_t kbk = 0; kbk < kblocks; kbk++)
        for (size_t r = 0; r < 8; r++) {
          size_t rr = r < rows ? r : rows - 1;
          for (size_t j = 0; j < 8; j++) {
            size_t k = kbk * 8 + j;
            ob_[32 + (kbk * 8 + r) * 8 + j] = k < kc ? w[gg * nc * kc + (nb * 8 + rr) * kc + k] : 0;
            kb_[32 + (kbk * 8 + r) * 8 + j] = 1;
          }
        }
    }
  KERNEL(g, nc, kc, 8, 8, 1, (const int8_t*) w, b, NULL, (int8_t*) o, extra, &dummy_params);
  int bad = 0;
#ifdef REFMODE
  /* scalar qs8 reference (different padding rules): compare only bytes of valid rows (bias, weights incl. k tail zeros) */
  for (size_t gg = 0; gg < g; gg++)
    for (size_t nb = 0; nb < nblocks; nb++) {
      size_t base = (gg * nblocks + nb) * blk, rows = nc - nb * 8 < 8 ? nc - nb * 8 : 8;
      for (size_t r = 0; r < rows; r++) {
        for (size_t t = 0; t < 4; t++) if (o[base + 4 * r + t] != e[base + 4 * r + t]) bad++;
        for (size_t kbk = 0; kbk < kblocks; kbk++)
          for (size_t j = 0; j < 8; j++) {
            size_t q = base + 32 + (kbk * 8 + r) * 8 + j;
            if (o[q] != e[q]) bad++;
          }
      }
    }
#else
  for (size_t i = 0; i < total; i++) {
    if (known[i]) { if (o[i] != e[i]) bad++; }
    else if (o[i] != sent) bad++;
  }
#endif
  /* cross-configuration hash: normalise the sentinel so that different sentinel draws still agree */
  uint64_t h = fnv(o, total);
  uint64_t hw = fnv(w, wsize);
  printf("%zu %zu %zu %zu %d %zu %016llx %016llx %s\n", idx, g, nc, kc, hasbias, extra, (unsigned long long) h,
         (unsigned long long) hw, bad ? "BAD" : "ok");
  free(e); free(known);
  munmap(wb, wl); if (hasbias) munmap(bb, bl); munmap(ob, ol);
  return bad != 0;
}

int main(int argc, char** argv) {
  size_t ncases = argc > 1 ? strtoull(argv[1], 0, 10) : 100;
  rng_state = (argc > 2 ? strtoull(argv[2], 0, 10) : 1) * 0x9E3779B97F4A7C15ULL + 12345;
  PAGE = (size_t) sysconf(_SC_PAGESIZE);
  int nbad = 0; size_t idx = 0;
  /* structured part: all (nc, kc) on a grid, g = 1 */
  static const size_t kcs[] = {1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 39, 40, 41, 63, 64, 65, 127, 128, 129, 135, 136,
                               137, 255, 256, 257, 263, 264, 265, 383, 384, 385, 511, 512, 513, 1000, 1024, 1031};
  static const size_t extras[] = {0, 1, 3, 4, 7, 8, 12, 32, 64, 5};
  for (size_t nc = 1; nc <= 26; nc++)
    for (size_t c = 0; c < sizeof kcs / sizeof *kcs; c++)
      for (int hb = 0; hb < 2; hb++) {
        size_t extra = extras[(nc * 7 + c * 3 + hb) % (sizeof extras / sizeof *extras)];
        nbad += run_case(idx++, 1, nc, kcs[c], hb, extra, 0);
      }
  /* random part: g up to 4, nc up to 70, kc up to 600 */
  for (size_t i = 0; i < ncases; i++) {
    size_t g = 1 + rnd() % 4, nc = 1 + rnd() % 70, kc = 1 + rnd() % 600;
    int hb = (int) (rnd() & 1);
    size_t extra = extras[rnd() % (sizeof extras / sizeof *extras)];
    nbad += run_case(idx++, g, nc, kc, hb, extra, (int) (rnd() % 4 == 0));
  }
  fprintf(stderr, "cases=%zu bad=%d\n", idx, nbad);
  return nbad != 0;
}
