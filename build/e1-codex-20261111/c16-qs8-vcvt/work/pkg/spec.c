#include "proof/bridge/bridge.h"
int equivalent(size_t batch,const int8_t* input,int8_t* output_a,int8_t* output_b,const struct xnn_qs8_cvt_params* params)
/*@ With (A : list Z) (izp : Z) (m : Z) (ozp : Z)
    (vf128 : Z -> Z) (vf256 : Z -> Z) (vf512 : Z -> Z)
Require 0 < batch && batch <= (2*9223372036854775807-6) && batch % sizeof(int8_t)==0 && sizeof(int8_t)==1 && input != 0 && output_a != 0 && output_b != 0 && params != 0 &&
    0 < input && input+batch+7 <= (2*9223372036854775807+2) &&
    0 < output_a && output_a+batch <= (2*9223372036854775807+1) && 0 < output_b && output_b+batch <= (2*9223372036854775807+1) &&
    cvt_domain(izp,m,ozp) && -128<=izp && izp<=127 && 1<=m && m<=32768 && -128<=ozp && ozp<=127 && cvt_input(A) && Zlength(A)==batch+7 &&
    vsl_ok(64,vf128) && vsl_ok(128,vf256) && vsl_ok(256,vf512) &&
    CharArray::full(input,batch+7,A) * CharArray::undef_full(output_a,batch) * CharArray::undef_full(output_b,batch) * store(&(params->scalar.input_zero_point), short, izp) * store(&(params->scalar.multiplier), int, m) * store(&(params->scalar.output_zero_point), short, ozp)
Ensure __return==1 && CharArray::full(input@pre,batch@pre+7,A) *
    CharArray::full(output_a@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A))) * CharArray::full(output_b@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A))) * store(&(params->scalar.input_zero_point), short, izp) * store(&(params->scalar.multiplier), int, m) * store(&(params->scalar.output_zero_point), short, ozp) */
{
  test_neon(batch,input,output_a,params) /*@ where A=A, izp=izp, m=m, ozp=ozp, vf128=vf128, vf256=vf256, vf512=vf512 */;
  test_rvv(batch,input,output_b,params) /*@ where A=A, izp=izp, m=m, ozp=ozp, vf128=vf128, vf256=vf256, vf512=vf512 */;
  int result=compare_outputs(output_a,output_b,batch)
    /*@ where X=cvt_values(izp,m,ozp,sublist(0,batch,A)), Y=cvt_values(izp,m,ozp,sublist(0,batch,A)) */;
  return result;
}
