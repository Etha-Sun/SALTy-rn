#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#else
#include <riscv_vector.h>
#endif
struct xnn_qs8_rsum_params { char unused; };
#define XNN_OOB_READS
#define XNN_ALIGN(n) __attribute__((aligned(n)))
#define XNN_UNLIKELY(c) (c)
#define XNN_ARCH_ARM64 1
#if defined(__aarch64__)
#ifdef RSUM_KERNEL
#include RSUM_KERNEL
#else
#include "../impl/qs8-rsum.A-neon.c"
#endif
#define KERNEL test_neon
#else
#ifdef RSUM_KERNEL
#include RSUM_KERNEL
#else
#include "../impl/qs8-rsum.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
static uint32_t state=0x18e9a71u;
static uint32_t next(void) { state^=state<<13; state^=state>>17; state^=state<<5; return state; }
int main(void) {
  const size_t lengths[]={1,2,3,7,8,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,2047,2048,2049,4095,4096,4097,8191,8192,8193,16383,16384,16385,32767,32768,32769,65537,16777216};
  struct xnn_qs8_rsum_params params={0};
  size_t cases=0; uint64_t digest=0;
  for(size_t li=0;li<sizeof(lengths)/sizeof(lengths[0]);li++) {
    size_t n=lengths[li]; int8_t *input=malloc(n+15); assert(input);
    int32_t initial[]={0,(int32_t)(INT32_MIN+(int64_t)128*n),(int32_t)(INT32_MAX-(int64_t)127*n)};
    for(int pattern=0;pattern<6;pattern++) {
      int64_t sum=0;
      for(size_t j=0;j<n+15;j++) {
        int x=pattern==0 ? -128 : pattern==1 ? 127 : pattern==2 ? 0 : pattern==3 ? ((j&1)?127:-128) : pattern==4 ? (int)(j%256)-128 : (int)(next()%256)-128;
        input[j]=(int8_t)x; if(j<n)sum+=x;
      }
      for(size_t ii=0;ii<3;ii++) {
        int32_t init=initial[ii];
        if((int64_t)init-128*(int64_t)n<INT32_MIN || (int64_t)init+127*(int64_t)n>INT32_MAX)continue;
        int32_t out=init; int64_t expected=(int64_t)init+sum;
        assert(expected>=INT32_MIN && expected<=INT32_MAX);
        KERNEL(n,input,&out,&params);
#ifdef RSUM_NEGATIVE
        expected+=1;
#endif
        if(out!=expected) { printf("FAIL n=%zu pattern=%d init=%d out=%d expected=%lld\n",n,pattern,init,out,(long long)expected);free(input);return 1; }
        digest=digest*UINT64_C(6364136223846793005)+(uint32_t)out;
        cases++;
      }
    }
    free(input);
  }
  printf("PASS cases=%zu digest=%016llx\n",cases,(unsigned long long)digest);
  return 0;
}
