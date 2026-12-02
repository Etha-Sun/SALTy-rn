// Kernel-level differential harness of the x24 transposec package (E2-15).  One program, compiled for every kernel
// (-DKERN=<symbol>): SSSE3 source natively, RVV target for riscv64 (run under QEMU by proof/x16/difftest/run_kernels.py).
//   dtx domain : every case of the equivalence domain of spec.c (block_width, block_height >= 1, the stride asserts of the kernels);
//                output buffer pre-filled with a sentinel; prints one line per case:
//                  D bw bh is os digest=<FNV-1a of the bytes outputs_related compares> oracle=<0|1> guard=<0|1>
//                oracle = the written bytes equal the scalar transpose of the input; guard = no byte outside the output window changed.
//   dtx edge   : cases outside the domain that the kernel asserts do NOT exclude (block_width = 0 or block_height = 0); every case runs
//                in a forked child so that a crash is a recorded result; prints
//                  E bw bh is os status=<exit|signal> changed=<number of output bytes that differ from the sentinel> digest=<FNV-1a of the output buffer>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern void KERN(const void*, void*, size_t, size_t, size_t, size_t);

#define ESZ 3
#define PAD 128
#define GUARD 0xA5
#define BUF (1 << 21)
static uint8_t ibuf[BUF], obuf[BUF];

static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (uint32_t)(rs >> 16); }

static uint64_t fnv(uint64_t h, uint8_t b) { return (h ^ b) * 0x100000001B3ull; }

static int accepted(size_t bw, size_t bh, size_t is, size_t os) {
  return os >= bh * ESZ && is >= bw * ESZ;  // the two asserts of both kernels (unconditional)
}

static void domain_case(size_t bw, size_t bh, size_t is, size_t os) {
  if (bw < 1 || bh < 1 || !accepted(bw, bh, is, os)) return;
  size_t ilen = (bh - 1) * is + ESZ * bw;   // the RVV target reads exactly this window; the SSSE3 kernel over-reads up to 13 bytes beyond it (16-byte row loads at byte offset 12 * g) (the buffer has 64 bytes of padding, XNN_OOB_READS)
  size_t olen = (bw - 1) * os + bh * ESZ;
  if (ilen + 2 * PAD + 64 > BUF || olen + 2 * PAD > BUF) return;
  for (size_t i = 0; i < ilen + 2 * PAD + 64; i++) ibuf[i] = (uint8_t) rnd();
  memset(obuf, GUARD, olen + 2 * PAD);
  const uint8_t* in = ibuf + PAD;
  uint8_t* out = obuf + PAD;
  KERN(in, out, is, os, bw, bh);
  int guard = 1;
  for (size_t i = 0; i < PAD; i++) if (obuf[i] != GUARD || obuf[PAD + olen + i] != GUARD) guard = 0;
  int oracle = 1;
  uint64_t h = 0xCBF29CE484222325ull;
  for (size_t j = 0; j < bw; j++)
    for (size_t r = 0; r < ESZ * bh; r++) {
      uint8_t got = out[j * os + r];
      h = fnv(h, got);
      if (got != in[(r / ESZ) * is + j * ESZ + (r % ESZ)]) oracle = 0;
    }
  printf("D %zu %zu %zu %zu digest=%016llx oracle=%d guard=%d\n", bw, bh, is, os, (unsigned long long) h, oracle, guard);
}

static void edge_case(size_t bw, size_t bh, size_t is, size_t os) {
  if (!accepted(bw, bh, is, os)) return;
  size_t olen = 64 * 1024;
  for (size_t i = 0; i < sizeof ibuf; i++) ibuf[i] = (uint8_t) rnd();
  memset(obuf, GUARD, 2 * PAD + olen);
  fflush(stdout);
  pid_t p = fork();
  if (p == 0) {
    alarm(3);   // the RVV original never terminates for block_width = 0, block_height = 0 (2^64 passes without memory access)
    KERN(ibuf + PAD, obuf + PAD, is, os, bw, bh);
    _exit(0);
  }
  int st = 0;
  waitpid(p, &st, 0);
  // the child wrote into its own copy of obuf; rerun in the parent only when the child exited normally
  if (WIFEXITED(st) && WEXITSTATUS(st) == 0) KERN(ibuf + PAD, obuf + PAD, is, os, bw, bh);
  uint64_t h = 0xCBF29CE484222325ull;
  size_t changed = 0;
  for (size_t i = 0; i < 2 * PAD + olen; i++) { h = fnv(h, obuf[i]); changed += obuf[i] != GUARD; }
  if (WIFEXITED(st)) printf("E %zu %zu %zu %zu status=exit%d changed=%zu digest=%016llx\n", bw, bh, is, os, WEXITSTATUS(st), changed, (unsigned long long) h);
  else printf("E %zu %zu %zu %zu status=signal%d changed=%zu digest=%016llx\n", bw, bh, is, os, WTERMSIG(st), changed, (unsigned long long) h);
}

int main(int argc, char** argv) {
  const int domain = argc < 2 || strcmp(argv[1], "edge") != 0;
  if (!domain) {
    static const size_t ws[] = {0, 1, 2, 3, 8, 9, 17}, hs[] = {0, 1, 2, 3, 8, 9, 17};
    for (size_t a = 0; a < sizeof ws / sizeof ws[0]; a++)
      for (size_t b = 0; b < sizeof hs / sizeof hs[0]; b++) {
        if (ws[a] != 0 && hs[b] != 0) continue;
        edge_case(ws[a], hs[b], 64, 64);
        edge_case(ws[a], hs[b], 0, 0);
        edge_case(ws[a], hs[b], 40, 48);
      }
    return 0;
  }
  const size_t extra_i[] = {0, ESZ, 7 * ESZ, 64}, extra_o[] = {0, ESZ, 5 * ESZ, 96};
  const size_t big[] = {65, 96, 127, 128, 129, 130, 255, 257};
  for (size_t bw = 1; bw <= 40; bw++)
    for (size_t bh = 1; bh <= 40; bh++)
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) {
          size_t is = bw * ESZ + extra_i[a], os = bh * ESZ + extra_o[b];
          domain_case(bw, bh, is, os);
          if (bh == 1) domain_case(bw, bh, extra_i[a] + 3 * ESZ + 5, os);
          if (bw == 1) domain_case(bw, bh, is, extra_o[b] + 3 * ESZ + 5);
        }
  for (size_t x = 0; x < sizeof big / sizeof big[0]; x++)
    for (size_t y = 0; y < sizeof big / sizeof big[0]; y++) {
      domain_case(big[x], big[y], big[x] * ESZ + 16, big[y] * ESZ + 8);
      domain_case(big[x], 33, big[x] * ESZ, 33 * ESZ);
      domain_case(31, big[y], 31 * ESZ + 40, big[y] * ESZ);
    }
  return 0;
}
