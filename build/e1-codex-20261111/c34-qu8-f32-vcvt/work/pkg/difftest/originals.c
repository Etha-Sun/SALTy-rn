#include <stdint.h>
#include <stddef.h>
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef NEON
#include <arm_neon.h>
#else
#include <riscv_vector.h>
#endif
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
struct xnn_qu8_f32_cvt_params { struct { int32_t zero_point; float scale; } scalar; };
#ifdef NEON
#include "../impl/qu8-f32-vcvt.A-neon.c"
#define KERNEL test_neon
#else
#include "../impl/qu8-f32-vcvt.Bopt-rvv.c"
#define KERNEL test_rvv
#ifdef LOWERED
#define test_rvv test_lowered
#include "qu8-f32-vcvt.Bopt-rvv.lowered.c"
#undef test_rvv
#endif
#endif

static uint32_t bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float from_bits(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
int main(void) {
  static const unsigned lengths[] = {1,2,3,4,5,6,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,513};
  static const uint32_t scales[] = {0x3f800000,0x3d4ccccd,0xbf800000,0,0x80000000,1,0x80000001,0x007fffff,0x00800000,0x7f7fffff,0x7f800000,0xff800000,0x7fc12345,0x7f812345};
  uint8_t input[528], saved[528]; float out[528];
#ifdef LOWERED
  float lowered[528];
#endif
  unsigned case_id = 0;
  for (unsigned z=0; z<258; ++z) {
    const int32_t zp = z<256 ? (int32_t)z : (z==256 ? 256 : -1);
    for (unsigned si=0; si<sizeof(scales)/sizeof(scales[0]); ++si) {
      for (unsigned li=0; li<sizeof(lengths)/sizeof(lengths[0]); ++li) {
        unsigned n=lengths[li];
        for (unsigned i=0;i<528;++i) { input[i]=(uint8_t)(i*73+z*17+li); out[i]=from_bits(0x4f123456); }
        input[0]=0; memcpy(saved,input,sizeof(input));
        struct xnn_qu8_f32_cvt_params p={{zp,from_bits(scales[si])}};
        KERNEL(n,input,out,&p);
        if (memcmp(input,saved,sizeof(input)) || p.scalar.zero_point!=zp || bits(p.scalar.scale)!=scales[si]) return 2;
        for (unsigned i=n;i<528;++i) if(bits(out[i])!=0x4f123456) return 3;
#ifdef LOWERED
        for (unsigned i=0;i<528;++i) lowered[i]=from_bits(0x4f123456);
        test_lowered(n,input,lowered,&p);
        if (memcmp(out,lowered,sizeof(out))) return 4;
#endif
        printf("%u %d %08x %u",case_id++,zp,scales[si],n);
        for (unsigned i=0;i<n;++i) printf(" %08x",bits(out[i]));
        putchar('\n');
      }
    }
  }
  return 0;
}
