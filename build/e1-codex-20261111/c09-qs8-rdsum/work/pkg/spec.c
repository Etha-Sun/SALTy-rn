/* Target contract for frozen original A and Bopt under approved C-005 and C-018.
   Original A retains the separately recorded domain-external counterexample. */
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef int int32_t;
struct xnn_qs8_rsum_params { char _; };
/*@ Import Coq Require Import Qs8Rdsum.Spec */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion)
 (e1_inputs : RDMap -> Z -> Z -> Z -> Z -> Prop)
 (e1_zero : RDMap -> Z -> Z -> Z -> Prop)
 (e1_C005 : Z -> list Z -> Prop)
 (e1_results : RDMap -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (IntArray::full : Z -> Z -> list Z -> Assertion) */
void test_neon(size_t rows,size_t channels,const int8_t* input,size_t input_stride,const int8_t* zero,int32_t* output,const struct xnn_qs8_rsum_params* restrict params)
/*@ With (M:RDMap) (Init:list Z)
 Require 0<rows && rows<=18446744073709551615 && 0<channels && channels<=4611686018427387903 && 0<=input_stride && input_stride<=18446744073709551615 && input>0 && output>0 && e1_C005(rows,Init) && e1_inputs(M,input,rows,channels,input_stride) && e1_zero(M,zero,rows,channels) && rd_mem(M) * IntArray::full(output,channels,Init)
 Ensure rd_mem(M) * IntArray::full(output@pre,channels@pre,e1_results(M,input@pre,rows@pre,channels@pre,input_stride@pre,Init)) */;
void test_rvv(size_t rows,size_t channels,const int8_t* input,size_t input_stride,const int8_t* zero,int32_t* output,const struct xnn_qs8_rsum_params* params)
/*@ With (M:RDMap) (Init:list Z)
 Require 0<rows && rows<=18446744073709551615 && 0<channels && channels<=4611686018427387903 && 0<=input_stride && input_stride<=18446744073709551615 && input>0 && output>0 && e1_C005(rows,Init) && e1_inputs(M,input,rows,channels,input_stride) && e1_zero(M,zero,rows,channels) && rd_mem(M) * IntArray::full(output,channels,Init)
 Ensure rd_mem(M) * IntArray::full(output@pre,channels@pre,e1_results(M,input@pre,rows@pre,channels@pre,input_stride@pre,Init)) */;
