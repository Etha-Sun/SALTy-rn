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
#include "../impl/f32-vcmul.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifdef LOWERED_RVV_BODY
#include LOWERED_RVV_BODY
#else
#include "../impl/f32-vcmul.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif

#include "../spec/compare.c"

static uint32_t rng = 0x31415926;
static uint32_t next(void) {
  rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng;
}
static void put(float *p, uint32_t u) { memcpy(p, &u, 4); }
static uint32_t bits(const float *p) { uint32_t u; memcpy(&u, p, 4); return u; }
int main(void) {
#if defined(__aarch64__)
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  assert(fpcr == 0);
#else
  unsigned frm;
  __asm__ volatile("csrr %0, frm" : "=r"(frm));
  assert(frm == 0);
#endif
  static const size_t lengths[] = {1,2,3,4,5,7,8,9,15,16,17,23,24,25,31,32,33,47,48,49,63,64,65,95,96,97,127,128,129,255,256,257};
  static const uint32_t special[] = {0,0x80000000,1,0x80000001,0x007fffff,0x00800000,0x3f800000,0xbf800000,0x3f800001,0x3f7fffff,0x7f7fffff,0xff7fffff,0x7f800000,0xff800000,0x7fc00001,0x7f800001,0xffc01234};
  float a[520], b[520], out[520], expected_out[520];
  struct xnn_f32_default_params params = {0};
  for (size_t c=0; c<sizeof(lengths)/sizeof(lengths[0]); ++c) {
    size_t n=lengths[c];
    for (unsigned mode=0; mode<4; ++mode) {
      for (size_t i=0; i<520; ++i) { put(a+i,0); put(b+i,0); put(out+i,0x4f123456); }
      for (size_t i=0; i<2*n; ++i) {
        uint32_t x=next(), y=next();
        if (mode==0) {
          a[i]=(float)((int)(x%2001)-1000)*0.0625f;
          b[i]=(float)((int)(y%2001)-1000)*0.0625f;
        } else if (mode==1) {
          put(a+i,(x&0x807fffff)|((100+x%50)<<23));
          put(b+i,(y&0x807fffff)|((100+y%50)<<23));
        } else if (mode==2) {
          if ((x&0x7f800000)==0x7f800000) x^=0x00800000;
          if ((y&0x7f800000)==0x7f800000) y^=0x00800000;
          put(a+i,x); put(b+i,y);
        } else {
          put(a+i,special[(i+c)%17]); put(b+i,special[(3*i+c+1)%17]);
        }
      }
      float before_a[520], before_b[520];
      memcpy(before_a,a,sizeof(a)); memcpy(before_b,b,sizeof(b));
      KERNEL(4*n,a,b,out,&params);
      assert(!memcmp(a,before_a,sizeof(a)) && !memcmp(b,before_b,sizeof(b)));
      for (size_t i=2*n; i<520; ++i) assert(bits(out+i)==0x4f123456);
      for (size_t j=0; j<n; ++j) {
        volatile float p=a[j]*b[j], q=a[n+j]*b[n+j];
        volatile float r=a[j]*b[n+j], t=a[n+j]*b[j];
        float re=p-q, im=r+t;
        expected_out[j]=re;expected_out[n+j]=im;
        uint32_t expected[2]={bits(&re),bits(&im)};
        uint32_t actual[2]={bits(out+j),bits(out+n+j)};
        for (unsigned part=0; part<2; ++part)
          assert(expected[part]==actual[part] ||
            ((expected[part]&0x7fffffff)>0x7f800000 && (actual[part]&0x7fffffff)>0x7f800000));
      }
      assert(compare_outputs(out,expected_out,2*n)==1);
      for (size_t j=0; j<2*n; ++j) {
        uint32_t u=bits(out+j);
        if ((u&0x7fffffff)<=0x7f800000) {
          uint32_t old=bits(expected_out+j);
          put(expected_out+j,u^1);
          assert(compare_outputs(out,expected_out,2*n)==0);
          put(expected_out+j,old);
          break;
        }
      }
      for (size_t i=0; i<2*n; ++i)
        printf("%zu %u %zu %08x %08x %08x %08x %08x\n",n,mode,i,bits(a+i%n),bits(a+n+i%n),bits(b+i%n),bits(b+n+i%n),bits(out+i));
    }
  }
  return 0;
}
