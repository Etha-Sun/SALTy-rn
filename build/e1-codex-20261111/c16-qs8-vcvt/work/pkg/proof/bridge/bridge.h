#define NULL 0
#define XNN_OOB_READS
#define __RISCV_VXRM_RNU 0
#define __RISCV_VXRM_RDN 2
typedef short int16_t;
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
#include "neon/neon_contracts.h"
struct xnn_qs8_cvt_params {
  struct {
    int16_t input_zero_point;
    int32_t multiplier;
    int16_t output_zero_point;
  } scalar;
};
/*@ Import Coq Require Import CvtModel VektoRvv.RvvModel */
/*@ Extern Coq (cvt_values : Z -> Z -> Z -> list Z -> list Z)
 (cvt_domain : Z -> Z -> Z -> Prop) (cvt_input : list Z -> Prop)
 (vsl_ok : Z -> (Z -> Z) -> Prop) */
#include "proof/strategies/qs8_array_def.h"
/*@ include strategies "proof/strategies/qs8_array.strategies" */
/*@ Import Coq Require Import observation */
/*@ Extern Coq (outputs_related : list Z -> list Z -> Prop) */
void test_neon(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const struct xnn_qs8_cvt_params* restrict params)
/*@ With (A : list Z) (izp : Z) (m : Z) (ozp : Z)
    (vf128 : Z -> Z) (vf256 : Z -> Z) (vf512 : Z -> Z)
Require 0 < batch && batch <= (2*9223372036854775807-6) && batch % sizeof(int8_t)==0 && sizeof(int8_t)==1 && input != 0 && output != 0 && params != 0 &&
    0 < input && input+batch+7 <= (2*9223372036854775807+2) &&
    0 < output && output+batch <= (2*9223372036854775807+1) &&
    cvt_domain(izp,m,ozp) && -128<=izp && izp<=127 && 1<=m && m<=32768 && -128<=ozp && ozp<=127 && cvt_input(A) && Zlength(A)==batch+7 &&
    vsl_ok(64,vf128) && vsl_ok(128,vf256) && vsl_ok(256,vf512) &&
    CharArray::full(input,batch+7,A) * CharArray::undef_full(output,batch) * store(&(params->scalar.input_zero_point), short, izp) * store(&(params->scalar.multiplier), int, m) * store(&(params->scalar.output_zero_point), short, ozp)
Ensure CharArray::full(input@pre,batch@pre+7,A) *
    CharArray::full(output@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A))) * store(&(params->scalar.input_zero_point), short, izp) * store(&(params->scalar.multiplier), int, m) * store(&(params->scalar.output_zero_point), short, ozp) */;
void test_rvv(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const struct xnn_qs8_cvt_params* restrict params) XNN_OOB_READS
/*@ With (A : list Z) (izp : Z) (m : Z) (ozp : Z)
    (vf128 : Z -> Z) (vf256 : Z -> Z) (vf512 : Z -> Z)
Require 0 < batch && batch <= (2*9223372036854775807-6) && batch % sizeof(int8_t)==0 && sizeof(int8_t)==1 && input != 0 && output != 0 && params != 0 &&
    0 < input && input+batch+7 <= (2*9223372036854775807+2) &&
    0 < output && output+batch <= (2*9223372036854775807+1) &&
    cvt_domain(izp,m,ozp) && -128<=izp && izp<=127 && 1<=m && m<=32768 && -128<=ozp && ozp<=127 && cvt_input(A) && Zlength(A)==batch+7 &&
    vsl_ok(64,vf128) && vsl_ok(128,vf256) && vsl_ok(256,vf512) &&
    CharArray::full(input,batch+7,A) * CharArray::undef_full(output,batch) * store(&(params->scalar.input_zero_point), short, izp) * store(&(params->scalar.multiplier), int, m) * store(&(params->scalar.output_zero_point), short, ozp)
Ensure CharArray::full(input@pre,batch@pre+7,A) *
    CharArray::full(output@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A))) * store(&(params->scalar.input_zero_point), short, izp) * store(&(params->scalar.multiplier), int, m) * store(&(params->scalar.output_zero_point), short, ozp) */;
int compare_outputs(const int8_t* x, const int8_t* y, size_t n)
/*@ With (X:list Z) (Y:list Z)
Require 0<=n && n<=(2*9223372036854775807-6) && sizeof(int8_t)==1 &&
 Zlength(X)==n && Zlength(Y)==n && outputs_related(X,Y) && X==Y &&
 CharArray::full(x,n,X) * CharArray::full(y,n,Y)
Ensure __return==1 && CharArray::full(x@pre,n@pre,X) * CharArray::full(y@pre,n@pre,Y) */;
