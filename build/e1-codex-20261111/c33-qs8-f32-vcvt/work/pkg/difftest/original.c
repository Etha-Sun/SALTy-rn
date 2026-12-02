#include "../contracts/runtime.h"
#include <stdio.h>
#include <string.h>
#ifdef TEST_NEON
#include <arm_neon.h>
#ifdef LOWERED_NEON_BODY
#define qcp_assert(c) assert(c)
#include LOWERED_NEON_OPS
#include LOWERED_NEON_BODY
#else
#include "../impl/qs8-f32-vcvt.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifdef LOWERED_RVV_BODY
#include LOWERED_RVV_BODY
#else
#include "../impl/qs8-f32-vcvt.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
static uint32_t state = 0x1297abcd;
static uint32_t next(void) { state ^= state << 13; state ^= state >> 17; state ^= state << 5; return state; }
static uint32_t bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static int8_t input[1040];
static float output[1040];
int main(void) {
  const int32_t zps[] = {128, -129, -128, -127, -7, 0, 1, 126, 127};
  const uint32_t scales[] = {0x3f800000, 0x3d4ccccd, 0x00000000, 0x80000000,
    0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0x00000001,
    0x007fffff, 0x00800000, 0x7f7fffff, 0xbf800000};
  const size_t ns[] = {1,2,3,4,5,6,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,511,512,513,1024};
  unsigned id = 0;
  for (size_t z=0; z<sizeof(zps)/sizeof(zps[0]); ++z)
    for (size_t s=0; s<sizeof(scales)/sizeof(scales[0]); ++s)
      for (size_t t=0; t<sizeof(ns)/sizeof(ns[0]); ++t) {
        struct xnn_qs8_f32_cvt_params p;
        p.scalar.zero_point=zps[z]; memcpy(&p.scalar.scale, &scales[s], 4);
        size_t n=ns[t];
        for(size_t i=0;i<n+7;i++) input[i]=(int8_t)next();
        if (z < 2) input[0]=0;
        for(size_t i=0;i<1040;i++) output[i]=-123.0f;
        KERNEL(n,input,output,&p);
        printf("%u %d %08x %zu",id++,zps[z],scales[s],n);
        for(size_t i=0;i<n;i++) printf(" %08x",bits(output[i]));
        puts("");
        for(size_t i=n;i<1040;i++) if(bits(output[i])!=bits(-123.0f)) return 2;
      }
  return 0;
}
