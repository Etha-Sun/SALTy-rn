#include "spec/interface.h"
/* [VEKTO-C-018] Separate input and output resources. */
int equivalent(size_t batch,const uint8_t *input,uint32_t *neon_output,uint32_t *rvv_output,const struct xnn_qs8_rsum_params *restrict params)
/*@ With (A : list Z) (Init : Z) (vf : Z -> Z)
Require 0 < batch && input != 0 && neon_output != 0 && rvv_output != 0 && params != 0 && vsl_ok(C32_LANES,vf) &&
UCharArray::full(input,batch+15,A) * data_at(neon_output,unsigned int,Init) * data_at(rvv_output,unsigned int,Init)
Ensure __return == 1 && UCharArray::full(input@pre,batch@pre+15,A) *
data_at(neon_output@pre,unsigned int,rs_mod(Init+rs_pref(A,batch@pre))) * data_at(rvv_output@pre,unsigned int,rs_mod(Init+rs_pref(A,batch@pre))) */
{
  test_neon(batch,input,neon_output,params) /*@ where A = A, Init = Init */;
  test_rvv(batch,input,rvv_output,params) /*@ where A = A, Init = Init, vf = vf */;
  return *neon_output == *rvv_output;
}

/* A concrete stack-allocated call witnesses the public contract's input domain. */
int witness(void)
/*@ With (vf : Z -> Z) Require vsl_ok(C32_LANES,vf) && emp Ensure __return == 1 && emp */
{
  uint8_t input[16] = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};
  uint32_t a = 0;
  uint32_t b = 0;
  int ok = equivalent(1,(const uint8_t*)&input,&a,&b,(const struct xnn_qs8_rsum_params*)&input)
    /*@ where A = repeat_Z(0,16), Init = 0, vf = vf */;
  /*@ Assert ok == 1 && UCharArray::full(input,16,repeat_Z(0,16)) *
      data_at(&a,unsigned int,0) * data_at(&b,unsigned int,0) */
  return ok;
}
