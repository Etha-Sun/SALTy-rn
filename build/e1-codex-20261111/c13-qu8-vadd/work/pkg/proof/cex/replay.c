/* Test harness only. Kernel, scalar reference, and init bodies are included verbatim. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <assert.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/microparams-init.h"
#if defined(__aarch64__)
#include <arm_neon.h>
#else
#include <riscv_vector.h>
#endif
#include KERNEL_FILE
#include "qu8-vadd/gen/qu8-vadd-minmax-scalar-u1.c"

static uint8_t a[65536+7], b[65536+7], out[65536], gold[65536];

int main(void) {
  const size_t lengths[] = {1,2,7,8,9,31,32,33,63,64,65,127,128,129,65536};
  const int cases =
#ifdef FIXED_REGRESSION
    12;
#else
    4;
#endif
  for (int c=0; c<cases; c++) {
    struct xnn_quantization_params qa = {.zero_point=c<2?1:0, .scale=c==2?255.0f:1.0f};
    struct xnn_quantization_params qb = {.zero_point=0, .scale=c==1?0.5f:(c==2?255.0f:1.0f)};
    struct xnn_quantization_params qy = {.zero_point=c==3?128:0, .scale=1.0f};
    if(c==4) {qa.scale=qb.scale=0x1.0p-10f; qy.zero_point=128;}
    if(c==5) {qa.scale=qb.scale=255.0f; qa.zero_point=qb.zero_point=qy.zero_point=255;}
    if(c==6) {qa.scale=0x1.0p-10f; qb.scale=0.5f; qa.zero_point=qy.zero_point=255; qb.zero_point=128;}
    if(c==7) {qa.scale=255.0f; qb.scale=0x1.0p-10f; qa.zero_point=qy.zero_point=128; qb.zero_point=255;}
    if(c==8) {qb.scale=-1.0f; qa.zero_point=128; qb.zero_point=255;}
    if(c==9) {qa.scale=-1.0f; qa.zero_point=255; qb.zero_point=128;}
    if(c==10) {qa.scale=qb.scale=-1.0f; qa.zero_point=qb.zero_point=qy.zero_point=128;}
    if(c==11) {qa.scale=-255.0f; qb.scale=0x1.0p-10f; qa.zero_point=qy.zero_point=128; qb.zero_point=255;}
    struct xnn_qu8_add_minmax_params p;
    xnn_init_qu8_add_minmax_scalar_params(&p,&qa,&qb,&qy);
    printf("params %d az=%u bz=%u ma=%d mb=%d shift=%d bias=%d oz=%d lo=%u hi=%u\n",
       c,p.scalar.a_zero_point,p.scalar.b_zero_point,p.scalar.a_multiplier,
       p.scalar.b_multiplier,p.scalar.shift,p.scalar.bias,p.scalar.output_zero_point,
       p.scalar.output_min,p.scalar.output_max);
    for (size_t j=0;j<sizeof(lengths)/sizeof(lengths[0]);j++) {
      size_t n=lengths[j];
      for(size_t i=0;i<n+7;i++) {
        a[i]=n==65536?(uint8_t)(i>>8):(c==2?3:0);
        b[i]=n==65536?(uint8_t)i:(c==2?255:0);
      }
      KERNEL_ENTRY(n,a,b,out,&p);
      xnn_qu8_vadd_minmax_ukernel__scalar_u1(n,a,b,gold,&p);
      size_t bad=0,first=n;
      unsigned long long h=1469598103934665603ULL;
      for(size_t i=0;i<n;i++) {
        if(out[i]!=gold[i]) {bad++; if(first==n)first=i;}
        h=(h^out[i])*1099511628211ULL;
      }
      printf("case %d n=%zu bad=%zu first=%zu got=%u gold=%u hash=%016llx\n",
          c,n,bad,first,first<n?out[first]:out[0],first<n?gold[first]:gold[0],h);
      if(c==0 && n==2) {
        printf("witness n=2 readable=9 a=0,0 b=0,0 out=%u,%u gold=%u,%u\n",
          out[0],out[1],gold[0],gold[1]);
      }
    }
  }
  return 0;
}
