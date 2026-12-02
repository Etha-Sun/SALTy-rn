/* [VEKTO-C-018] The input, two outputs, and parameter fields are separated.
 * Public real-init domain and padding are documented in spec/DOMAIN.md.
 * A is frozen NEON; B is the separately registered BOPT-004 repair.
 * Per-VLEN callee contracts are extracted verbatim from the checked units.
 */
#include "kernel_contracts.h"
#include "spec/compare_outputs.c"

int equivalent(size_t batch, const int8_t* input, int8_t* out_neon,
               int8_t* out_rvv, const struct xnn_qs8_lrelu_params* params)
/*@ With (A:list Z) (vf:Z->Z) ZP PM NM OZ
 Require qlr_byte_list(A) && sizeof(int8_t)==1 && batch % sizeof(int8_t)==0 &&
  0<batch && batch<=(2*9223372036854775807-6) && Zlength(A)==batch+7 &&
  input!=0 && out_neon!=0 && out_rvv!=0 && params!=0 && 0<input && 0<out_neon && 0<out_rvv &&
  input+batch+7<=(2*9223372036854775807+2) && out_neon+batch<=(2*9223372036854775807+2) && out_rvv+batch<=(2*9223372036854775807+2) &&
  vsl_ok(VLMAX,vf) && -128<=ZP && ZP<=127 && 1<=PM && PM<=32768 &&
  -32767<=NM && NM<=32768 && NM!=0 && -128<=OZ && OZ<=127 &&
  CharArray::full(input,batch+7,A) * CharArray::undef_full(out_neon,batch) * CharArray::undef_full(out_rvv,batch) *
  store(&(params->scalar.input_zero_point),int,ZP) * store(&(params->scalar.positive_multiplier),int,PM) *
  store(&(params->scalar.negative_multiplier),int,NM) * store(&(params->scalar.output_zero_point),int,OZ)
 Ensure __return==1 && CharArray::full(input@pre,batch@pre+7,A) *
  CharArray::full(out_neon@pre,batch@pre,qlr_values(batch@pre,ZP,PM,NM,OZ,A)) *
  CharArray::full(out_rvv@pre,batch@pre,qlr_values(batch@pre,ZP,PM,NM,OZ,A)) *
  store(&(params@pre->scalar.input_zero_point),int,ZP) * store(&(params@pre->scalar.positive_multiplier),int,PM) *
  store(&(params@pre->scalar.negative_multiplier),int,NM) * store(&(params@pre->scalar.output_zero_point),int,OZ) */
{
 test_neon(batch,input,out_neon,params) /*@ where A=A,ZP=ZP,PM=PM,NM=NM,OZ=OZ */;
 test_rvv(batch,input,out_rvv,params) /*@ where A=A,vf=vf,ZP=ZP,PM=PM,NM=NM,OZ=OZ */;
 return compare_outputs(out_neon,out_rvv,batch) /*@ where X=qlr_values(batch,ZP,PM,NM,OZ,A) */;
}
