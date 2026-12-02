#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
struct xnn_f32_default_params { char unused; };
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (__builtin_expect(!!(x), 0))
#if defined(__aarch64__)
#include <arm_neon.h>
#ifdef LOWERED_NEON_BODY
#include LOWERED_NEON_OPS
#define qcp_assert(c) assert(c)
#include LOWERED_NEON_BODY
#else
#include "../impl/f32-vdiv.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifdef LOWERED_RVV_BODY
#include LOWERED_RVV_BODY
#else
#include "../impl/f32-vdiv.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
#include "../spec/compare.c"
static const uint32_t special[] = {0,0x80000000,1,0x80000001,0x007fffff,0x807fffff,0x00800000,0x80800000,0x3f000000,0xbf000000,0x3f800000,0xbf800000,0x7f7fffff,0xff7fffff,0x7f800000,0xff800000,0x7f800001,0xff800001,0x7fc01234,0xffc05678,0x7fffffff,0xffffffff};
static const size_t lengths[] = {1,2,3,4,5,7,8,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257};
int main(void) {
#if defined(__aarch64__)
  uint64_t fpcr; __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr)); assert(fpcr == 0);
#else
  unsigned frm; __asm__ volatile("csrr %0, frm" : "=r"(frm)); assert(frm == 0);
#endif
  float cx=1.0f,cy=2.0f;
  assert(compare_outputs(&cx,&cx,1)==1);
  assert(compare_outputs(&cx,&cy,1)==0);
  float a[264], b[264], out[264];
  uint32_t state=0xabcddcba;
  for (unsigned k=0;k<64;++k) {
    for (unsigned li=0;li<sizeof(lengths)/sizeof(lengths[0]);++li) {
      size_t n=lengths[li];
      for (size_t i=0;i<n+3;++i) {
        state^=state<<13;state^=state>>17;state^=state<<5;
        uint32_t x=k<44?special[(i+k)%22]:state;
        state^=state<<13;state^=state>>17;state^=state<<5;
        uint32_t y=k<44?special[(i+k/2+3)%22]:state;
        if(k==1) {x=0;y=0x3f800000;}
        if(k==0 && i==0) {x=0x7fc01234;y=0x3f800000;}
        memcpy(a+i,&x,4);memcpy(b+i,&y,4);
      }
      KERNEL(n*4,a,b,out,NULL);
      for(size_t i=0;i<n;++i) {
        uint32_t x,y,z;memcpy(&x,a+i,4);memcpy(&y,b+i,4);memcpy(&z,out+i,4);
        printf("%u %zu %zu %08x %08x %08x\n",k,n,i,x,y,z);
      }
    }
  }
}
