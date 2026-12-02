/* Harness only. Each translation unit includes a frozen kernel verbatim.
 * No intrinsic or copy replacement definitions appear here. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <assert.h>
#include "src/xnnpack/common.h"
#if defined(NEON_LOWERED)
#include <arm_neon.h>
#include "../proof/lowered-neon/qcp_neon_ptr_ops.h"
#include "../proof/lowered-neon/x32-packw-gemm-goi.A-neon.normalized.c"
#define KERNEL test_neon
#elif defined(NEON)
#include <arm_neon.h>
#include "../impl/x32-packw-gemm-goi.A-neon.c"
#define KERNEL test_neon
#elif defined(FIXED_LOWERED)
#include "../proof/lowered-fixed/x32-packw-gemm-goi.Bopt_fixed-rvv.lowered.c"
#define KERNEL test_rvv
#elif defined(FIXED)
#include "../variants/x32-packw-gemm-goi.Bopt_fixed-rvv.c"
#define KERNEL test_rvv
#elif defined(LOWERED)
#include "../proof/lowered-rvv/x32-packw-gemm-goi.Bopt-rvv.lowered.c"
#define KERNEL test_rvv
#else
#include "../impl/x32-packw-gemm-goi.Bopt-rvv.c"
#define KERNEL test_rvv
#endif

static uint32_t weights[1024], bias[32], output[2048];
int main(void) {
  const size_t ns[] = {1,2,3,4,5,8,9};
  const size_t ks[] = {1,2,3,7,8,9,16,17,32,33};
  const size_t es[] = {0,1,3};
  for (size_t g=1; g<=3; g++)
  for (size_t ni=0; ni<7; ni++)
  for (size_t ki=0; ki<10; ki++)
  for (size_t ei=0; ei<3; ei++)
  for (int has_bias=0; has_bias<2; has_bias++)
  for (int fill=0; fill<2; fill++) {
    const size_t nc=ns[ni], kc=ks[ki], eb=es[ei];
    const size_t count=g*((nc+1)/2)*(2+2*kc+eb)+8;
    assert(count<=2048 && g*nc*kc<=1024);
    for (size_t i=0; i<g*nc*kc; i++) weights[i]=0x40000000u+(uint32_t)i;
    for (size_t i=0; i<g*nc; i++) bias[i]=0x3f800000u+(uint32_t)i;
    for (size_t i=0; i<count; i++) output[i]=fill ? 0xdeadbeefu : 0;
    KERNEL(g,nc,kc,2,1,1,weights,has_bias ? bias : NULL,NULL,output,4*eb,NULL);
    if (fwrite(output,sizeof(uint32_t),count,stdout)!=count) return 2;
  }
  return ferror(stdout) ? 2 : 0;
}
