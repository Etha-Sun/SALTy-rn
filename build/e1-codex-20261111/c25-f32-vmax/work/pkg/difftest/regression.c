#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "prelude.h"
#ifdef NDEBUG
#error "Regression assertions must remain enabled"
#endif
#if defined(__aarch64__)
#include "../impl/f32-vmax.A-neon.c"
#include LOWERED_OPS
#define test_neon test_lowered
#define qcp_assert(c) assert(c)
#include LOWERED_BODY
#undef test_neon
#define KERNEL test_neon
#else
#include "../impl/f32-vmax.Bopt-rvv.c"
#define test_rvv test_lowered
#include LOWERED_BODY
#undef test_rvv
#define KERNEL test_rvv
#endif
#include "../spec/compare.c"
static uint32_t bits(float x) { uint32_t u; memcpy(&u,&x,4); return u; }
static float ofbits(uint32_t u) { float x; memcpy(&x,&u,4); return x; }
static uint32_t rng=123456789;
static uint32_t random_bits(void) {
  rng^=rng<<13; rng^=rng>>17; rng^=rng<<5;
  return (rng&0x7fffffff)>0x7f800000 ? rng&0xff7fffff : rng;
}
static int64_t key(uint32_t u) { return u>>31 ? -(int64_t)(u&0x7fffffff) : u; }
static uint32_t oracle(uint32_t a,uint32_t b) {
  if (!(a&0x7fffffff) && !(b&0x7fffffff)) return a&b;
  return key(a)>key(b)?a:b;
}
int main(void) {
#if defined(__aarch64__)
  __asm__ volatile("msr fpcr, xzr");
#else
  __asm__ volatile("csrw fcsr, zero");
#endif
  static const uint32_t special[]={0,0x80000000,1,0x80000001,0x007fffff,0x807fffff,0x00800000,0x80800000,0x7f7fffff,0xff7fffff,0x7f800000,0xff800000,0x3f800000,0xbf800000};
  float a[264],b[264],aa[264],bb[264],x[264],y[264];
  struct xnn_f32_default_params params={0}; size_t calls=0,lanes=0;
  for (size_t n=1;n<=260;n++) for (unsigned mode=0;mode<16;mode++) {
    for(size_t i=0;i<264;i++) {
      a[i]=ofbits(mode<14?special[(i+mode)%14]:random_bits());
      b[i]=ofbits(mode<14?special[(i*3+mode/2)%14]:random_bits());
      x[i]=y[i]=ofbits(0xdeadbeef);
    }
    memcpy(aa,a,sizeof a);memcpy(bb,b,sizeof b);
    KERNEL(n*4,a,b,x,&params);test_lowered(n*4,a,b,y,&params);
    assert(!memcmp(a,aa,sizeof a)&&!memcmp(b,bb,sizeof b));
    assert(compare_outputs(x,y,n)==1);
    y[0]=ofbits((bits(x[0])&0x7fffffff)==0?0x3f800000:0);
    assert(compare_outputs(x,y,n)==0);
    y[0]=x[0];
    for(size_t i=0;i<n;i++) {
      uint32_t expected=oracle(bits(a[i]),bits(b[i]));
      assert(bits(x[i])==expected&&bits(y[i])==expected);
    }
    for(size_t i=n;i<264;i++)assert(bits(x[i])==0xdeadbeef&&bits(y[i])==0xdeadbeef);
    calls+=2; lanes+=n;
  }
  printf("{\"calls\":%zu,\"lanes_per_body\":%zu,\"exact_bits_passed\":true}\n",calls,lanes);
}
