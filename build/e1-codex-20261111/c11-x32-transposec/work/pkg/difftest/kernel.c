/* The original source is included verbatim; no kernel body is reimplemented. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <assert.h>
#ifdef NEON
#include <arm_neon.h>
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#define KERNEL xnn_x32_transposec_ukernel__8xv2_rvv
#endif
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#ifdef NEON
#ifdef LOWERED
#include "qcp_neon_ptr_ops.h"
#include "x32-transposec.A-neon.normalized.c"
#else
#include "x32-transposec.A-neon.c"
#endif
#else
#ifdef LOWERED
#include "x32-transposec.Bopt-rvv.lowered.c"
#else
#include "x32-transposec.Bopt-rvv.c"
#endif
#endif

enum { IN_WORDS=128*64, OUT_WORDS=64*128 };
static uint32_t input[IN_WORDS], saved[IN_WORDS], output[OUT_WORDS], oracle[OUT_WORDS];
static unsigned cases;
static uint64_t digest=1469598103934665603ULL;
static int run_case(size_t h, size_t w, size_t si, size_t so, unsigned seed) {
  assert((h-1)*si+w+1 < IN_WORDS && (w-1)*so+h < OUT_WORDS);
  uint32_t x=seed;
  for (size_t i=0;i<IN_WORDS;i++) { x=x*1664525u+1013904223u; input[i]=x; }
  memcpy(saved,input,sizeof(input));
  for (size_t i=0;i<OUT_WORDS;i++) { output[i]=oracle[i]=0x55ab21deu ^ (uint32_t)i; }
  for (size_t r=0;r<h;r++) for (size_t c=0;c<w;c++) oracle[c*so+r]=input[r*si+c];
  KERNEL(input,output,si*4,so*4,w,h);
  if (memcmp(input,saved,sizeof(input))) { puts("FAIL input changed"); return 0; }
  for (size_t i=0;i<OUT_WORDS;i++) {
    if(output[i]!=oracle[i]) {
      printf("FAIL h=%zu w=%zu si=%zu so=%zu word=%zu got=%08x expected=%08x\n",
             h,w,si,so,i,output[i],oracle[i]); return 0;
    }
    digest=(digest^output[i])*1099511628211ULL;
  }
  cases++;
  return 1;
}
int main(void) {
  for(size_t h=1;h<=65;h++) for(size_t w=1;w<=33;w++) {
    if(!run_case(h,w,(w+1)&~(size_t)1,h,17u+(unsigned)(h*37+w))) return 1;
    if(!run_case(h,w,64,128,91u+(unsigned)(h*37+w))) return 1;
  }
  /* Unused strides may be zero when their dimension is one. */
  for(size_t w=1;w<=33;w++) if(!run_case(1,w,0,128,7u)) return 1;
  for(size_t h=1;h<=65;h++) if(!run_case(h,1,64,0,11u)) return 1;
  printf("PASS cases=%u digest=%016llx\n",cases,(unsigned long long)digest);
  for(size_t i=0;i<IN_WORDS;i++) input[i]=0;
  for(size_t i=0;i<OUT_WORDS;i++) output[i]=0x55ab21deu;
  input[0]=0xa1234567u;
  KERNEL(input,output,64,64,0,1);
  printf("ZERO_WIDTH h=1 w=0 input0=%08x output0=%08x\n",input[0],output[0]);
  return 0;
}
