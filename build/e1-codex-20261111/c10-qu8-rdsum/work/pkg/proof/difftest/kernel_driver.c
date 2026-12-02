/* Actual kernel bodies and real ISA intrinsics; scalar oracle is independent. */
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <time.h>
#include <math.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#if defined(NEON)
#include <arm_neon.h>
#if defined(LOWERED)
#include "qcp_neon_ptr_ops.h"
#include "qcp_floor_u64_host.h"
#include "neon-host-kernel.c"
#else
#include "qu8-rdsum.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#if defined(LOWERED)
#include "qu8-rdsum.Bopt-rvv.lowered.c"
#else
#include "qu8-rdsum.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
#include "compare.inc"
static unsigned int rng_state = 0x6d2b79f5;
static unsigned int next(void) { rng_state ^= rng_state<<13; rng_state ^= rng_state>>17; rng_state ^= rng_state<<5; return rng_state; }
int main(int argc, char **argv) {
  struct xnn_qs8_rsum_params p = {0};
  if (argc > 1) {
    const size_t rows = strtoull(argv[1], 0, 10), channels = 32, stride = 32;
    const size_t len = rows * stride + 64;
    uint8_t *in = mmap(0, len, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(in != MAP_FAILED); in[0] = 1;
    uint8_t zero[64] = {0}; uint32_t out[32] = {0};
    clock_t start = clock();
    KERNEL(rows, channels, in, stride, zero, out, &p);
    printf("{\"rows\":%zu,\"first\":%u,\"expected\":1,\"cpu_seconds\":%.3f}\n", rows, out[0], (double)(clock()-start)/CLOCKS_PER_SEC);
    for (int j=1;j<32;j++) assert(out[j] == 0);
    munmap(in, len); return 0;
  }
  const size_t rs[] = {1,2,3,6,7,8,9,13,14,15,31,32,33,251,252,253,255,256,257,503,504,505,511,512,513,1025};
  const size_t cs[] = {1,2,3,4,5,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129};
  unsigned int cases=0; unsigned long long digest=0;
  for(size_t a=0;a<sizeof(rs)/sizeof(rs[0]);a++) for(size_t b=0;b<sizeof(cs)/sizeof(cs[0]);b++) for(int pat=0;pat<3;pat++) {
    size_t r=rs[a], c=cs[b], st=c+16;
    uint8_t *in=malloc((r+8)*st+64), *zero=calloc(c+64,1);
    uint32_t *out=malloc((c+4)*4), *want=malloc((c+4)*4);
    assert(in && zero && out && want);
    for(size_t j=0;j<(r+8)*st+64;j++) in[j]=pat==0?0:pat==1?255:(uint8_t)next();
    for(size_t j=0;j<c+4;j++) want[j]=out[j]=next();
    for(size_t j=0;j<c;j++) for(size_t i=0;i<r;i++) want[j]+=in[i*st+j];
    KERNEL(r,c,in,st,zero,out,&p);
    for(size_t j=0;j<c+4;j++) { if(out[j]!=want[j]) { fprintf(stderr,"r=%zu c=%zu pattern=%d lane=%zu got=%u want=%u\n",r,c,pat,j,out[j],want[j]); return 1; } digest = digest*33 + out[j]; }
    assert(rdsum_equal_u32(c,out,want)==1);
    want[0]^=1;
    assert(rdsum_equal_u32(c,out,want)==0);
    want[0]^=1;
    cases++; free(in);free(zero);free(out);free(want);
  }
  printf("{\"cases\":%u,\"digest\":%llu,\"mismatches\":0}\n",cases,digest); return 0;
}
