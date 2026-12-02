#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#include <math.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#ifdef USE_NEON
#include <arm_neon.h>
#ifndef KERNEL_SOURCE
#define KERNEL_SOURCE "../../impl/qs8-rdsum.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifndef KERNEL_SOURCE
#define KERNEL_SOURCE "../../impl/qs8-rdsum.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
#include KERNEL_SOURCE
#include "public_helpers.inc"
static uint32_t rng = 0x98bca321;
static uint32_t next(void) { rng ^= rng<<13; rng ^= rng>>17; rng ^= rng<<5; return rng; }
int main(int argc, char **argv) {
  static const size_t rr[] = {1,2,3,4,5,6,7,8,15,16,17,239,240,241,251,252,253,254,503,504,505,1009};
  static const size_t cc[] = {1,2,3,4,5,6,7,8,9,15,16,17,23,24,25,31,32,33,63,64,65,127,128,129};
  struct xnn_qs8_rsum_params params = {0};
  if (argc > 1) {
    size_t rows = strtoull(argv[1], NULL, 0);
    int8_t in[32], zero[32] = {0}; int32_t out[16] = {0};
    if(argc>2) {
      const size_t stride=16;
      int8_t *readable=calloc(rows*stride+64,1);
      if(!readable) return 2;
      memset(readable,1,16);
      KERNEL(rows,16,readable,stride,zero,out,&params);
      printf("layout rows=%zu stride=%zu bits=%08x expected=00000001\n",rows,stride,(uint32_t)out[0]);
      free(readable);
    } else {
      memset(in,1,sizeof in);
      KERNEL(rows,16,in,0,zero,out,&params);
      printf("large rows=%zu bits=%08x expected=%08x\n",rows,(uint32_t)out[0],(uint32_t)rows);
    }
    return 0;
  }
  unsigned cases=0; uint64_t hash=1469598103934665603ULL;
  for (size_t a=0;a<sizeof rr/sizeof *rr;a++) for (size_t b=0;b<sizeof cc/sizeof *cc;b++)
  for(unsigned mode=0;mode<4;mode++) {
    size_t rows=rr[a], channels=cc[b], stride=mode==3 ? 0 : channels + (mode==2 ? 13 : 0);
    size_t bytes=rows*stride+channels+64;
    int8_t *in=malloc(bytes), *zero=calloc(channels+64,1);
    int32_t *out=malloc((channels+16)*sizeof *out), *want=malloc(channels*sizeof *want);
    if(!in||!zero||!out||!want)return 2;
    for(size_t k=0;k<bytes;k++) in[k]=mode==0?-128:mode==1?127:(int8_t)next();
    for(size_t c=0;c<channels+16;c++)rdsum_put_i32(out,c,c<channels?(int32_t)(next()%20001)-10000:0x12345678);
    for(size_t c=0;c<channels;c++) {
      int64_t val=rdsum_get_i32(out,c);
      for(size_t r=0;r<rows;r++)val+=in[r*stride+c];
      rdsum_put_i32(want,c,(int32_t)val);
    }
    KERNEL(rows,channels,in,stride,zero,out,&params);
    if(!rdsum_equal_i32(channels,out,want)) return 3;
    for(size_t c=0;c<channels+16;c++) {
      int32_t expected=c<channels?want[c]:0x12345678;
      if(out[c]!=expected) {fprintf(stderr,"mismatch rows=%zu channels=%zu mode=%u c=%zu got=%d want=%d\n",rows,channels,mode,c,out[c],expected);return 1;}
      hash^=(uint32_t)out[c];hash*=1099511628211ULL;
    }
    free(in);free(zero);free(out);free(want);cases++;
  }
  printf("PASS cases=%u hash=%016llx\n",cases,(unsigned long long)hash);
  return 0;
}
