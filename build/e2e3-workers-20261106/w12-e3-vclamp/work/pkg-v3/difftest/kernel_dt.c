/* Differential harness for the vclamp kernels (original sources from impl/ included verbatim).
 * Build: -DKERN_NEON or -DKERN_AVX2, -DSIGNED=1 (s8) or 0 (u8).  Reads cases "batch lo hi seed" on stdin;
 * prints "batch lo hi ok hex(output) hex(input)".  Input has exactly batch+15 readable bytes (page guard after),
 * the output has exactly batch writable bytes (page guard after); canaries below the output are checked. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#if SIGNED
#define KSRC_NEON "impl/s8-vclamp-neon-u64.c"
#define KSRC_AVX2 "impl/s8-vclamp-avx2-u128.c"
#define KNAME_NEON xnn_s8_vclamp_ukernel__neon_u64
#define KNAME_AVX2 xnn_s8_vclamp_ukernel__avx2_u128
typedef int8_t elem_t;
#else
#define KSRC_NEON "impl/u8-vclamp-neon-u64.c"
#define KSRC_AVX2 "impl/u8-vclamp-avx2-u128.c"
#define KNAME_NEON xnn_u8_vclamp_ukernel__neon_u64
#define KNAME_AVX2 xnn_u8_vclamp_ukernel__avx2_u128
typedef uint8_t elem_t;
#endif
#ifdef KERN_NEON
#include KSRC_NEON
#define KERNEL KNAME_NEON
#else
#include KSRC_AVX2
#define KERNEL KNAME_AVX2
#endif

static uint64_t rng_state;
static uint32_t rnd(void) { rng_state = rng_state * 6364136223846793005ULL + 1442695040888963407ULL; return (uint32_t)(rng_state >> 33); }

static void* map_end_guard(size_t usable, unsigned char** base_out, size_t* total_out) {
  size_t pg = 4096, rounded = (usable + 64 + pg - 1) / pg * pg, total = rounded + pg;
  unsigned char* base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) { perror("mmap"); exit(2); }
  if (mprotect(base + rounded, pg, PROT_NONE)) { perror("mprotect"); exit(2); }
  *base_out = base; *total_out = total;
  return base + rounded - usable;
}

int main(void) {
  unsigned long batch; long lo, hi; unsigned long long seed;
  while (scanf("%lu %ld %ld %llu", &batch, &lo, &hi, &seed) == 4) {
    rng_state = seed * 0x9E3779B97F4A7C15ULL + 12345;
    unsigned char *ib, *ob; size_t it, ot;
    elem_t* in = (elem_t*) map_end_guard(batch + 15, &ib, &it);
    elem_t* out = (elem_t*) map_end_guard(batch, &ob, &ot);
    for (size_t i = 0; i < batch + 15; i++) in[i] = (elem_t) rnd();
    unsigned char* below = (unsigned char*) out - 64;
    memset(below, 0xA5, 64);
    for (size_t i = 0; i < batch; i++) out[i] = (elem_t) 0x5A;
#if SIGNED
    struct xnn_s8_minmax_params p;
#else
    struct xnn_u8_minmax_params p;
#endif
    p.scalar.min = lo; p.scalar.max = hi;
    KERNEL(batch, in, out, &p);
    int ok = 1;
    for (int i = 0; i < 64; i++) if (below[i] != 0xA5) ok = 0;
    printf("%lu %ld %ld %d ", batch, lo, hi, ok);
    for (size_t i = 0; i < batch; i++) printf("%02x", (unsigned) (uint8_t) out[i]);
    printf(" ");
    for (size_t i = 0; i < batch + 15; i++) printf("%02x", (unsigned) (uint8_t) in[i]);
    printf("\n");
    munmap(ib, it); munmap(ob, ot);
  }
  return 0;
}
