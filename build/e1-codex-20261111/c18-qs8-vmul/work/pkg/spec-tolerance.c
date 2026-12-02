/* [VEKTO-R-候选] XNNPACK-domain tolerance observation; strict target remains spec.c. [VEKTO-C-018] */
#include "proof/bridge/bridge.h"
#include "proof/comparator/compare.h"
/*@ Import Coq Require Import Qs8Model.ModelTolerance */
/*@ Extern Coq (qs8_tolerance_domain : fp32 -> Z -> Prop) (qs8_tolerance_lists : list Z -> list Z -> Prop) */
int equivalent_observe(size_t batch, const int8_t *a, const int8_t *b,
               int8_t *out_a, int8_t *out_b,
               const union xnn_qs8_mul_minmax_params *params)
/*@ With (M : RDMap) (az : Z) (bz : Z) (sc : fp32) (oz : Z) (lo : Z) (hi : Z) (vf : Z -> Z)
 Require qs8_tolerance_domain(sc,oz) && vsl_ok(C18_VLMAX,vf) && 0 < batch && batch % sizeof(int8_t) == 0 && a != 0 && b != 0 && out_a != 0 && out_b != 0 && params != 0 &&
 -128 <= az && az <= 127 && -128 <= bz && bz <= 127 && -32768 <= oz && oz <= 32767 &&
 -128 <= lo && lo <= 127 && -128 <= hi && hi <= 127 && rd_window(M,a,batch+7) && rd_window(M,b,batch+7) &&
 rd_mem(M) * CharArray::undef_full(out_a,batch) * CharArray::undef_full(out_b,batch) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi)
 Ensure qs8_tolerance_lists(qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre)),qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) && qs8_cmp_result(__return,qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre)),qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) && rd_mem(M) *
 CharArray::full(out_a@pre,batch@pre,qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) *
 CharArray::full(out_b@pre,batch@pre,qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi) */
{
  test_neon(batch,a,b,out_a,params);
  test_rvv(batch,a,b,out_b,params) /*@ where vf=vf */;
  /*@ Assert qs8_tolerance_lists(qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre)),qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) && a == a@pre && b == b@pre && batch == batch@pre && out_a == out_a@pre && out_b == out_b@pre && params == params@pre && Zlength(qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) == batch && Zlength(qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) == batch &&
 rd_mem(M) * CharArray::full(out_a,batch,qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) * CharArray::full(out_b,batch,qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,a@pre),qs8_rd_values(batch@pre,M,b@pre))) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi) */
 return compare_bytes(batch,out_a,out_b);
}
