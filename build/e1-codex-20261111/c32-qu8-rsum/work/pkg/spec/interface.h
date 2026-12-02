#ifndef C32_N
#define C32_N 32
#endif
enum c32_profile { C32_LANES = C32_N };
typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef unsigned long long size_t;
struct xnn_qs8_rsum_params { char unused; };
/*@ Import Coq Require Import C32.Reduction */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)
(repeat_Z : {A} -> A -> Z -> list A)
(rs_pref : list Z -> Z -> Z) (rs_mod : Z -> Z) (vsl_ok : Z -> (Z -> Z) -> Prop) */
/*@ include strategies "c32.strategies" */
void test_neon(size_t batch,const uint8_t *input,uint32_t *output,const struct xnn_qs8_rsum_params *restrict params)
/*@ With (A : list Z) (Init : Z)
Require 0 < batch && input != 0 && output != 0 && params != 0 &&
UCharArray::full(input,batch+15,A) * data_at(output,unsigned int,Init)
Ensure UCharArray::full(input@pre,batch@pre+15,A) * data_at(output@pre,unsigned int,rs_mod(Init+rs_pref(A,batch@pre))) */;
void test_rvv(size_t batch,const uint8_t *input,uint32_t *output,const struct xnn_qs8_rsum_params *restrict params)
/*@ With (A : list Z) (Init : Z) (vf : Z -> Z)
Require 0 < batch && input != 0 && output != 0 && params != 0 && vsl_ok(C32_LANES,vf) &&
UCharArray::full(input,batch+15,A) * data_at(output,unsigned int,Init)
Ensure UCharArray::full(input@pre,batch@pre+15,A) * data_at(output@pre,unsigned int,rs_mod(Init+rs_pref(A,batch@pre))) */;
