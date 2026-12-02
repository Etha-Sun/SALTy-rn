/* Strict comparison remains the primary goal. The concrete witness disproves
 * universal equivalence; this C file is an executable comparator target, not
 * an established QCP theorem. The tolerance candidate is separately defined
 * in spec/observation.v and is not substituted here. [VEKTO-C-018] */
#include "proof/bridge/bridge.h"
int equivalent(size_t batch, const int8_t *a, const int8_t *b,
               int8_t *out_a, int8_t *out_b,
               const union xnn_qs8_mul_minmax_params *params)
/*@ With (M : RDMap) (az : Z) (bz : Z) (sc : fp32) (oz : Z) (lo : Z) (hi : Z) (vf : Z -> Z)
 Require vsl_ok(C18_VLMAX,vf) && 0 < batch && batch % sizeof(int8_t) == 0 && a != 0 && b != 0 && out_a != 0 && out_b != 0 && params != 0 &&
 -128 <= az && az <= 127 && -128 <= bz && bz <= 127 && -32768 <= oz && oz <= 32767 &&
 -128 <= lo && lo <= 127 && -128 <= hi && hi <= 127 && rd_window(M,a,batch+7) && rd_window(M,b,batch+7) &&
 rd_mem(M) * CharArray::undef_full(out_a,batch) * CharArray::undef_full(out_b,batch) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi)
 Ensure __return == 1 && rd_mem(M) *
 CharArray::full(out_a@pre,batch@pre,qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) *
 CharArray::full(out_b@pre,batch@pre,qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi) */
{
  test_neon(batch,a,b,out_a,params);
  test_rvv(batch,a,b,out_b,params) /*@ where vf=vf */;
  for(size_t i=0;i<batch;i++) {
    if(out_a[i]!=out_b[i]) return 0;
  }
  return 1;
}
