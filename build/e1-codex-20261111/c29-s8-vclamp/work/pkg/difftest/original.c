#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef SIDE_NEON
#include <arm_neon.h>
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
struct xnn_s8_minmax_params {
  struct { int32_t min; int32_t max; } scalar;
};
#ifdef LOWERED_NATIVE
#define qcp_assert(c) assert(c)
#include LOWERED_NATIVE
#else
#include "../impl/s8-vclamp.A-neon.c"
#endif
#define KERNEL test_neon
#else
#ifdef LOWERED_NATIVE
#include LOWERED_NATIVE
#else
#include "../impl/s8-vclamp.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
#include "../spec/compare.c"

/* Execute the frozen function bodies with independently allocated buffers. */
int main(void) {
  static const size_t sizes[] = {
    1,2,3,4,5,6,7,8,9,15,16,17,31,32,33,63,64,65,71,72,73,
    127,128,129,191,192,193,255,256,257,383,384,385,
    511,512,513,767,768,769,1023,1024,1025,1535,1536,1537
  };
  static const int bounds[][2] = {
    {1,0}, {-128,127}, {-100,100}, {-128,-128}, {127,127},
    {0,0}, {-1,1}, {-127,-126}, {126,127}, {127,-128},
    {-20,-21}, {0,1}, {-1,0}
  };
  for (size_t s=0; s<sizeof(sizes)/sizeof(sizes[0]); ++s) {
    size_t n=sizes[s];
    int8_t *input=malloc(n+16), *output=malloc(n), *checker=malloc(n);
    assert(input && output && checker);
    for (size_t b=0; b<sizeof(bounds)/sizeof(bounds[0]); ++b) {
      struct xnn_s8_minmax_params p;
      p.scalar.min=bounds[b][0]; p.scalar.max=bounds[b][1];
      for (unsigned pattern=0; pattern<4; ++pattern) {
        for (size_t i=0; i<n+16; ++i) {
          unsigned x=pattern==0 ? 0 : pattern==1 ? (unsigned)i :
                     pattern==2 ? (unsigned)(i*73+19) : (unsigned)(i*131+255);
          input[i]=(int8_t)(x & 255);
        }
        KERNEL(n,input,output,&p);
        for(size_t j=0;j<n;j++) checker[j]=output[j];
        assert(c29_same(n,output,checker)==1);
        checker[0]=(int8_t)((uint8_t)checker[0]^1);
        assert(c29_same(n,output,checker)==0);
        printf("%zu %d %d %u ",n,bounds[b][0],bounds[b][1],pattern);
        for (size_t i=0; i<n; ++i) printf("%02x",(unsigned)(uint8_t)output[i]);
        putchar('\n');
      }
    }
    free(input); free(output); free(checker);
  }
  return 0;
}
