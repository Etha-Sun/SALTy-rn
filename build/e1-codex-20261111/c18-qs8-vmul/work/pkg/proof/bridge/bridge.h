#ifndef C18_VLMAX
#define C18_VLMAX 32
#endif
/* Shared kernel contracts; the fresh gate checks their complete body interfaces. */
#include <stdint.h>
#include <stddef.h>
#include "../frontend/params.h"
/*@ Import Coq Require Import VektoRvv.RvvModel Qs8Model.KernelModel Qs8Model.MemoryModel */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion) (rd_window : RDMap -> Z -> Z -> Prop)
 (qs8_rd_inputs : RDMap -> Z -> Z -> Z -> Prop)
 (qs8_rd_values : Z -> RDMap -> Z -> list Z)
 (vsl_ok : Z -> (Z -> Z) -> Prop)
 (CharArray::full : Z -> Z -> list Z -> Assertion)
 (CharArray::undef_full : Z -> Z -> Assertion)
 (qs8_neon_list : Z -> Z -> fp32 -> Z -> Z -> Z -> list Z -> list Z -> list Z)
 (qs8_rvv_list : Z -> Z -> fp32 -> Z -> Z -> Z -> list Z -> list Z -> list Z) */
void test_neon(
    size_t batch,
    const int8_t* input_a,
    const int8_t* input_b,
    int8_t* output,
    const union xnn_qs8_mul_minmax_params* restrict params)
/*@ With (M : RDMap) (az : Z) (bz : Z) (sc : fp32) (oz : Z) (lo : Z) (hi : Z)
 Require 0 < batch && batch % sizeof(int8_t) == 0 && input_a != 0 && input_b != 0 && output != 0 && params != 0 &&
 -128 <= az && az <= 127 && -128 <= bz && bz <= 127 && -32768 <= oz && oz <= 32767 &&
 -128 <= lo && lo <= 127 && -128 <= hi && hi <= 127 && rd_window(M,input_a,batch+7) && rd_window(M,input_b,batch+7) &&
 rd_mem(M) * CharArray::undef_full(output,batch) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi)
 Ensure rd_mem(M) *
 CharArray::full(output@pre,batch@pre,qs8_neon_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,input_a@pre),qs8_rd_values(batch@pre,M,input_b@pre))) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi) */;
void test_rvv(
    size_t batch,
    const int8_t* restrict input_a,
    const int8_t* restrict input_b,
    int8_t* restrict output,
    const union xnn_qs8_mul_minmax_params* restrict params)
/*@ With (M : RDMap) (az : Z) (bz : Z) (sc : fp32) (oz : Z) (lo : Z) (hi : Z) (vf : Z -> Z)
 Require vsl_ok(C18_VLMAX,vf) && 0 < batch && batch % sizeof(int8_t) == 0 && input_a != 0 && input_b != 0 && output != 0 && params != 0 &&
 -128 <= az && az <= 127 && -128 <= bz && bz <= 127 && -32768 <= oz && oz <= 32767 &&
 -128 <= lo && lo <= 127 && -128 <= hi && hi <= 127 && rd_window(M,input_a,batch+7) && rd_window(M,input_b,batch+7) &&
 rd_mem(M) * CharArray::undef_full(output,batch) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi)
 Ensure rd_mem(M) *
 CharArray::full(output@pre,batch@pre,qs8_rvv_list(az,bz,sc,oz,lo,hi,qs8_rd_values(batch@pre,M,input_a@pre),qs8_rd_values(batch@pre,M,input_b@pre))) * store(&(params->scalar.a_zero_point), char, az) * store(&(params->scalar.b_zero_point), char, bz) * store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, oz) * store(&(params->scalar.output_min), char, lo) * store(&(params->scalar.output_max), char, hi) */;
