/* Test driver only. Kernels are included verbatim; the init translation unit
 * is linked separately from the pinned XNNPACK source. */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "../spec/compare_outputs.c"
#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/microparams-init.h"

#if defined(TEST_NEON_LOWERED)
void test_neon(size_t, const int8_t*, int8_t*,
              const struct xnn_qs8_lrelu_params* restrict);
#define KERNEL test_neon
#elif defined(TEST_NEON)
#include <arm_neon.h>
#include "../impl/qs8-vlrelu.A-neon.c"
#define KERNEL test_neon
#else
void test_rvv(size_t, const int8_t*, int8_t*,
              const struct xnn_qs8_lrelu_params* restrict);
#define KERNEL test_rvv
#endif

#include "src/qs8-vlrelu/gen/qs8-vlrelu-scalar-andxor-u1.c"

static const size_t lengths[] = {1,7,8,9,63,64,65,127,128,129,255,256,257,769};
static const struct {
  float iscale, oscale, slope;
  int32_t izp, ozp;
  int pattern;
} cases[] = {
  {128,1,0.5f,0,0,1},
  {1,1,128,0,0,-1},
  {1,1,0.25f,8,-4,0},
  {128,1,-0.5f,-128,127,0},
  {1,1,-127.99609375f,127,-128,0},
  {1,256,1,0,0,0}
};

int main(void) {
  static int8_t input[800], output[800], gold[800], saved[800];
  for (size_t c=0;c<sizeof(cases)/sizeof(cases[0]);c++) {
    union xnn_unary_params op = {0};
    union xnn_unary_uparams p = {0};
    op.leaky_relu.negative_slope=cases[c].slope;
    struct xnn_quantization_params iq={.zero_point=cases[c].izp,.scale=cases[c].iscale};
    struct xnn_quantization_params oq={.zero_point=cases[c].ozp,.scale=cases[c].oscale};
    xnn_init_qs8_lrelu_scalar_params(&p,&op,&iq,&oq);
    struct xnn_qs8_lrelu_params kernel_p = {{
      p.qs8_lrelu.scalar.input_zero_point,p.qs8_lrelu.scalar.positive_multiplier,
      p.qs8_lrelu.scalar.negative_multiplier,p.qs8_lrelu.scalar.output_zero_point}};
    struct xnn_qs8_lrelu_params saved_p=kernel_p;
    printf("PARAM %zu %d %d %d %d\n",c,kernel_p.scalar.input_zero_point,
      kernel_p.scalar.positive_multiplier,kernel_p.scalar.negative_multiplier,
      kernel_p.scalar.output_zero_point);
    for(size_t k=0;k<sizeof(lengths)/sizeof(lengths[0]);k++) {
      size_t n=lengths[k];
      for(size_t j=0;j<sizeof(input);j++)
        input[j]=cases[c].pattern ? (int8_t)cases[c].pattern : (int8_t)((j*73+19)%256-128);
      memcpy(saved,input,sizeof(input));
      memset(output,0x5a,sizeof(output));
      memset(gold,0x5a,sizeof(gold));
      xnn_qs8_vlrelu_ukernel__scalar_andxor_u1(n,input,gold,&p.qs8_lrelu);
      KERNEL(n,input,output,&kernel_p);
      if(memcmp(saved,input,sizeof(input)) || memcmp(&saved_p,&kernel_p,sizeof(kernel_p))) return 10;
      for(size_t j=n;j<sizeof(output);j++) if(output[j]!=0x5a || gold[j]!=0x5a) return 11;
      size_t mismatches=0;
      unsigned long long h=1469598103934665603ULL, g=h;
      for(size_t j=0;j<n;j++) {
        mismatches+=output[j]!=gold[j];
        h=(h^(uint8_t)output[j])*1099511628211ULL;
        g=(g^(uint8_t)gold[j])*1099511628211ULL;
      }
      if(compare_outputs(output,gold,n)!=(mismatches==0)) return 12;
      printf("RESULT %zu %zu %zu %d %d %llu %llu\n",c,n,mismatches,
        output[0],gold[0],h,g);
    }
  }
  return 0;
}
