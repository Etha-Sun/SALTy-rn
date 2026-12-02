/* Original kernels and XNNPACK init/scalar function bodies are included verbatim. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <assert.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/microparams-init.h"
#include "qs8-vcvt/gen/qs8-vcvt-scalar-u1.c"
#include "../proof/bridge/compare.c"
#ifdef TEST_NEON
#include <arm_neon.h>
#include "../impl/qs8-vcvt.A-neon.c"
#define TARGET test_neon
#elif defined(TEST_FIXED)
#include "../variants/qs8-vcvt.Bopt_fixed-rvv.c"
#define TARGET test_rvv
#elif defined(TEST_FIXED_LOWERED)
#include "fixed_lowered.c"
#define TARGET test_rvv
#elif defined(TEST_LOWERED)
#include "lowered.c"
#define TARGET test_rvv
#else
#include "../impl/qs8-vcvt.Bopt-rvv.c"
#define TARGET test_rvv
#endif

int main(void) {
  static const size_t lengths[] = {1,7,8,9,63,64,65,127,128,129,255,256,257,769};
  static const struct { int x, izp, ozp; float scale; } cases[] = {
    {1,0,0,1.0f}, {1,0,0,2.0f}, {127,-128,-100,255.0f/256.0f},
    {-128,127,127,1.0f/256.0f}, {127,-128,-128,32767.0f/256.0f}
  };
  int8_t input[800], saved[800], output[800], gold[800];
  for (size_t c=0;c<sizeof(cases)/sizeof(cases[0]);c++) {
    struct xnn_quantization_params iq = { .zero_point=cases[c].izp, .scale=cases[c].scale };
    struct xnn_quantization_params oq = { .zero_point=cases[c].ozp, .scale=1.0f };
    union xnn_unary_uparams p;
    memset(&p,0,sizeof(p));
    xnn_init_qs8_cvt_scalar_params(&p, NULL, &iq, &oq);
    printf("PARAM %zu %d %d %d\n",c,p.qs8_cvt.scalar.input_zero_point,
           p.qs8_cvt.scalar.multiplier,p.qs8_cvt.scalar.output_zero_point);
    for (size_t k=0;k<sizeof(lengths)/sizeof(lengths[0]);k++) {
      size_t n=lengths[k];
      memset(input,cases[c].x,sizeof(input)); memcpy(saved,input,sizeof(input));
      memset(output,0x55,sizeof(output)); memset(gold,0x55,sizeof(gold));
      struct xnn_qs8_cvt_params before = p.qs8_cvt;
      xnn_qs8_vcvt_ukernel__scalar_u1(n,input,gold,&p.qs8_cvt);
      TARGET(n,input,output,&p.qs8_cvt);
      assert(memcmp(input,saved,sizeof(input))==0);
      assert(memcmp(&p.qs8_cvt,&before,sizeof(before))==0);
      size_t mismatch=0;
      for(size_t i=0;i<n;i++) { assert(output[i]==output[0]); mismatch+=output[i]!=gold[i]; }
      for(size_t i=n;i<sizeof(output);i++) assert(output[i]==0x55);
      printf("CASE %zu %zu %d %d %zu\n",c,n,(int)gold[0],(int)output[0],mismatch);
    }
  }
#if defined(TEST_NEON) || defined(TEST_FIXED) || defined(TEST_FIXED_LOWERED)
  static const int multipliers[] = {1,127,128,255,256,257,511,512,32767,32768};
  static const int zero_points[] = {-128,-127,-100,-1,0,1,100,126,127};
  size_t calls=0;
  for(size_t mi=0;mi<sizeof(multipliers)/sizeof(multipliers[0]);mi++)
  for(size_t zi=0;zi<sizeof(zero_points)/sizeof(zero_points[0]);zi++)
  for(size_t oi=0;oi<sizeof(zero_points)/sizeof(zero_points[0]);oi++) {
    struct xnn_quantization_params iq = { .zero_point=zero_points[zi], .scale=(float)multipliers[mi]/256.0f };
    struct xnn_quantization_params oq = { .zero_point=zero_points[oi], .scale=1.0f };
    union xnn_unary_uparams p;
    memset(&p,0,sizeof(p));
    xnn_init_qs8_cvt_scalar_params(&p,NULL,&iq,&oq);
    assert(p.qs8_cvt.scalar.multiplier==multipliers[mi]);
    for(size_t k=0;k<sizeof(lengths)/sizeof(lengths[0]);k++) {
      size_t n=lengths[k];
      for(size_t i=0;i<sizeof(input);i++) input[i]=(int8_t)((i*73+mi*17+zi*13+oi*7)%256-128);
      memcpy(saved,input,sizeof(input));
      memset(output,0x55,sizeof(output));memset(gold,0x55,sizeof(gold));
      struct xnn_qs8_cvt_params before=p.qs8_cvt;
      xnn_qs8_vcvt_ukernel__scalar_u1(n,input,gold,&p.qs8_cvt);
      TARGET(n,input,output,&p.qs8_cvt);
      assert(memcmp(output,gold,sizeof(output))==0);
      assert(compare_outputs(output,gold,n)==1);
      gold[n-1]=(int8_t)(gold[n-1]^1);
      assert(compare_outputs(output,gold,n)==0);
      assert(memcmp(input,saved,sizeof(input))==0);
      assert(memcmp(&p.qs8_cvt,&before,sizeof(before))==0);
      calls++;
    }
  }
  printf("EXT %zu\n",calls);
#endif
  return 0;
}
