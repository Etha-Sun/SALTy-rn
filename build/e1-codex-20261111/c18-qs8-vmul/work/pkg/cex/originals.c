#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <fenv.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#if defined(__aarch64__)
#include <arm_neon.h>
#ifdef LOWERED
#include "../proof/lowered/neon/native-body.c"
#else
#include "../impl/qs8-vmul-minmax-fp32.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifdef LOWERED
#include "../proof/lowered/rvv/qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c"
#else
#include "../impl/qs8-vmul-minmax-fp32.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
int compare_bytes(unsigned long long n,const int8_t *a,const int8_t *b);
static int8_t a[65544], b[65544], out[65544], comparator_copy[65544];
static void check_comparator(size_t n) {
  assert(compare_bytes(n,out,out)==1);
  for(size_t i=0;i<n;i++) comparator_copy[i]=out[i];
  assert(compare_bytes(n,out,comparator_copy)==1);
  comparator_copy[n-1]=(out[n-1]==127 ? -128 : out[n-1]+1);
  assert(compare_bytes(n,out,comparator_copy)==0);
}
int main(void) {
  assert(fesetround(FE_TONEAREST)==0);
#if defined(__aarch64__)
  unsigned long fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  assert(fpcr==0);
#else
  unsigned long frm;
  __asm__ volatile("csrr %0, frm" : "=r"(frm));
  assert(frm==0);
#endif
  union xnn_qs8_mul_minmax_params p={0};
  p.scalar.a_zero_point=0; p.scalar.b_zero_point=0;
  p.scalar.scale=0.5f; p.scalar.output_zero_point=1;
  p.scalar.output_min=-128; p.scalar.output_max=127;
  const size_t sizes[]={1,2,3,4,7,8,9,17,31,32,33,63,64,65,127,128,129,255,256,257};
  for (size_t k=0;k<sizeof(sizes)/sizeof(sizes[0]);k++) {
    for(size_t i=0;i<65544;i++) {a[i]=1;b[i]=1;out[i]=90;}
    const int8_t *b_arg = k%3==0 ? a : k%3==1 ? a+1 : b;
    KERNEL(sizes[k],a,b_arg,out,&p);
    check_comparator(sizes[k]);
    printf("tie %zu",sizes[k]);
    for(size_t i=0;i<sizes[k];i++) printf(" %d",out[i]);
    puts("");
  }
  const float scales[]={0.5f,0.02f,0x1p-16f,255.0f};
  const int zps[]={1,-1,0,127,-128};
  for(size_t s=0;s<4;s++) for(size_t z=0;z<5;z++) {
    p.scalar.scale=scales[s];p.scalar.output_zero_point=zps[z];
    for(size_t i=0;i<65536;i++){a[i]=(int)(i/256)-128;b[i]=(int)(i%256)-128;}
    KERNEL(65536,a,b,out,&p);
    check_comparator(65536);
    printf("grid %zu %zu",s,z);
    for(size_t i=0;i<65536;i++) printf(" %d",out[i]);
    puts("");
  }
  return 0;
}
