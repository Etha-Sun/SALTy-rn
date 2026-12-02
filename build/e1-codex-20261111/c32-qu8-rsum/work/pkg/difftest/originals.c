#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct xnn_qs8_rsum_params { char unused; };
#define XNN_OOB_READS
#define XNN_ALIGN(n) __attribute__((aligned(n)))
#define XNN_UNLIKELY(x) __builtin_expect(!!(x), 0)
#if defined(__aarch64__)
#define XNN_ARCH_ARM64 1
#include <arm_neon.h>
#ifdef LOWERED_NEON_BODY
#include LOWERED_NEON_OPS
#define qcp_assert(c) assert(c)
#include LOWERED_NEON_BODY
#else
#include "../impl/qu8-rsum.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifdef LOWERED_RVV_BODY
#include LOWERED_RVV_BODY
#else
#include "../impl/qu8-rsum.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
static const size_t lengths[] = {
  1,2,3,7,8,15,16,17,31,32,33,63,64,65,127,128,129,
  2047,2048,2049,8063,8064,8065,16127,16128,16129,
  32255,32256,32257,64511,64512,64513,100003,16843010
};
static const uint32_t initial[] = {0,1,0x7fffffff,0xffffff00,0xffffffff};
int main(void) {
  uint32_t rng=0x12345678;
  struct xnn_qs8_rsum_params params={0};
  for (size_t c=0;c<sizeof(lengths)/sizeof(lengths[0]);++c) {
    size_t n=lengths[c];
    uint8_t *x=malloc(n+15), *saved=malloc(n+15);
    assert(x && saved);
    for (unsigned pattern=0;pattern<6;++pattern) {
      for (size_t i=0;i<n+15;++i) {
        rng=rng*1664525+1013904223;
        x[i]=pattern==0?0:pattern==1?255:pattern==2?(uint8_t)i:
          pattern==3?(i%2?255:0):pattern==4?(i%16==15?255:1):(uint8_t)(rng>>24);
      }
      memcpy(saved,x,n+15);
      uint32_t sum=0;
      for (size_t i=0;i<n;++i) sum+=x[i];
      for (unsigned k=0;k<sizeof(initial)/sizeof(initial[0]);++k) {
        uint32_t out[3]={0xabcdef01,initial[k],0x87654321};
        KERNEL(n,x,out+1,&params);
        assert(out[0]==0xabcdef01 && out[2]==0x87654321);
        assert(memcmp(saved,x,n+15)==0 && params.unused==0);
        assert(out[1]==(uint32_t)(initial[k]+sum));
        printf("%zu %u %u %08x\n",n,pattern,k,out[1]);
      }
    }
    free(saved);free(x);
  }
  return 0;
}
