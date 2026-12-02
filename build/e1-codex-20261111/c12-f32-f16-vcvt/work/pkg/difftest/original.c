#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#ifdef NEON_LOWERED
#include "../proof/lowered-neon-preprocessed/neon-host-body.c"
#else
#include "../impl/f32-f16-vcvt.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#if defined(LOWERED)
#include "../proof/lowered-rvv/f32-f16-vcvt.Bopt-rvv.lowered.c"
#else
#include "../impl/f32-f16-vcvt.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
#include "../compare.c"
static const uint32_t special[]={0x7fc00000,0xffc00000,0x7f800001,0xff800001,0x7fffffff,0xffffffff,0,0x80000000,0x7f800000,0xff800000,0x00000001,0x007fffff,0x00800000,0x33800000,0x33000000,0x387fc000,0x38800000,0x3f800000,0x3f801000,0x3f803000,0x477fe000,0x477ff000,0x47800000,0x7f7fffff};
static const size_t lengths[]={1,2,3,4,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257};
int main(void) {
#if defined(__aarch64__)
  __asm__ volatile("msr fpcr, xzr");
#else
  __asm__ volatile("csrw fcsr, zero");
#endif
  float input[260]; uint16_t output[257]; uint32_t state=0x5a123456;
  float witness_input[4]={0,0,0,0}; uint16_t witness_out[1], witness_expected[1]={0};
  KERNEL(4,witness_input,witness_out,NULL);
  if(compare_outputs(witness_out,witness_expected,1)!=1) return 2;
  unsigned cid=0;
  for(unsigned kind=0;kind<3;kind++) for(unsigned k=0;k<sizeof(lengths)/sizeof(lengths[0]);k++) {
    size_t n=lengths[k];
    for(size_t i=0;i<n+3;i++) {
      uint32_t bits;
      state^=state<<13;state^=state>>17;state^=state<<5;
      if(kind==0) bits=special[i%(sizeof(special)/sizeof(special[0]))];
      else if(kind==1) bits=state;
      else bits=(i==n-1 || i==0 || i==32 || i==64 || i==128) ? 0x7fc00000 : 0x3f800000;
      memcpy(input+i,&bits,4);
    }
    KERNEL(n*4,input,output,NULL);
    uint16_t checked[257];memcpy(checked,output,n*2);
    if(compare_outputs(output,checked,n)!=1) return 3;
    checked[n-1]^=1;
    if(compare_outputs(output,checked,n)!=0) return 4;
    for(size_t i=0;i<n;i++) {
      uint32_t bits;memcpy(&bits,input+i,4);
      printf("%u %zu %zu %08x %04x\n",cid,n,i,bits,output[i]);
    }
    cid++;
  }
  return 0;
}
