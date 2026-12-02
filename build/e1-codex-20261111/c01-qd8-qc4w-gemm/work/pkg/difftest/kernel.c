/* Original kernels are included verbatim. No semantic shim. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#ifdef TEST_NEON
#include <arm_neon.h>
#include "../impl/qd8-f32-qc4w-gemm-minmax.A-neon.c"
#define KERNEL test_neon
#else
#include "../impl/qd8-f32-qc4w-gemm-minmax.Bopt-rvv.c"
#define KERNEL test_rvv
#endif

static uint32_t get32(FILE* f) {
  uint32_t x; if (fread(&x,4,1,f)!=1) exit(10); return x;
}
static float ofbits(uint32_t x) { float f; memcpy(&f,&x,4); return f; }
static void read_exact(FILE* f,void* p,size_t n) {
  if (fread(p,1,n,f)!=n) exit(11);
}
int main(int argc,char** argv) {
  if(argc!=3) return 2;
#ifdef TEST_NEON
  uint64_t fpcr; __asm__ volatile("mrs %0, fpcr":"=r"(fpcr));
  if(fpcr!=0) return 20;
#else
  unsigned frm; __asm__ volatile("csrr %0, frm":"=r"(frm));
  if(frm!=0) return 21;
#endif
  FILE* f=fopen(argv[1],"rb"); FILE* o=fopen(argv[2],"wb");
  if(!f||!o) return 3;
  uint32_t count=get32(f);
  while(count--) {
    uint32_t n=get32(f), k=get32(f), stride=get32(f), zp=get32(f);
    uint32_t inv=get32(f), lo=get32(f), hi=get32(f);
    uint32_t an=get32(f), wn=get32(f);
    size_t slots=((n-1)/16)*(stride/4)+(n-1)%16+1;
    int8_t* a=malloc(an); void* w=malloc(wn);
    uint32_t* cb=malloc((slots+32)*4);
    if(!a||!w||!cb) return 4;
    read_exact(f,a,an);read_exact(f,w,wn);
    for(size_t j=0;j<slots+32;j++) cb[j]=0x5a5a5a5a;
    struct xnn_f32_qc4w_minmax_params p;
    p.scalar.min=ofbits(lo);p.scalar.max=ofbits(hi);p.scalar.kernel_zero_point=8;
    struct xnn_qd8_quantization_params q;
    memcpy(&q.zero_point,&zp,4);q.inv_scale=ofbits(inv);
    KERNEL(1,n,k,a,an,w,(float*)(cb+16),0,stride,&p,&q);
    if(fwrite(cb,4,slots+32,o)!=slots+32) return 12;
    free(a);free(w);free(cb);
  }
  if(fgetc(f)!=EOF) return 13;
  fclose(f);return fclose(o)!=0;
}
