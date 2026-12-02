#include <stdint.h>
#include <stddef.h>
#include <assert.h>
#include <stdio.h>
#include <string.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
struct xnn_f32_default_params { char nothing; };
#ifdef LOWERED_NEON_BODY
#include LOWERED_NEON_OPS
#define qcp_assert(c) assert(c)
#include LOWERED_NEON_BODY
#else
#include "../impl/f32-vmulc.A-neon.c"
#endif
#define kernel test_neon
#else
#ifdef LOWERED_RVV_BODY
#include LOWERED_RVV_BODY
#else
#include "../impl/f32-vmulc.Bopt-rvv.c"
#endif
#define kernel test_rvv
#endif
static uint32_t rng=0x71234567;
static uint32_t next(void) { rng^=rng<<13; rng^=rng>>17; rng^=rng<<5; return rng; }
int main(void) {
  static const uint32_t special[]={0,0x80000000,0x3f800000,0xbf800000,0x7f800000,0xff800000,0x7fc12345,0xffc54321,0x7f812345,0xff812345,1,0x80000001,0x7fffff,0x800000,0x7f7fffff,0xff7fffff,0x3f000000,0x40000000};
  static const size_t lengths[]={1,2,3,4,5,7,8,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,511,512,513};
  float a[516], out[513], b;
  struct xnn_f32_default_params p={0};
  for(size_t t=0;t<120;t++) {
    uint32_t bu=t<18?special[t]:next(); memcpy(&b,&bu,4);
    for(size_t l=0;l<sizeof(lengths)/sizeof(lengths[0]);l++) {
      size_t n=lengths[l];
      for(size_t i=0;i<n+3;i++) { uint32_t u=t<18?special[i%18]:next(); memcpy(a+i,&u,4); }
      kernel(n*4,a,&b,out,&p);
      if(fwrite(out,4,n,stdout)!=n) return 2;
    }
  }
  return 0;
}
