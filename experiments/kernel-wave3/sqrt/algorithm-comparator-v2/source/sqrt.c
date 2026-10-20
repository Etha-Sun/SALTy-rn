#include "shim.h"
/* Pure C, nearest-even binary32 sqrt, including all special values.
   A binary32 product has at most 48 significant bits, so double compares
   the candidate square exactly. Adjacent-float midpoint squares need at
   most 50 bits and are also exact. No libc calls or errno writes. */
/* Extracted comparator candidate: actual C implementation version v1.
   This private body is checked separately; the original scalar implementation
   remains under original/sqrt.c. */
/*@ requires sqrt_compare_word: word<=1602224128;
    requires sqrt_compare_input: !\is_NaN(x);
    terminates \true; assigns \nothing;
    ensures sqrt_compare_boolean: \result==0 || \result==1;
    ensures sqrt_compare_lower: \result!=0 ==> \le_double(
      \mul_double((double)from_repr32(word),(double)from_repr32(word)),(double)x);
    ensures sqrt_compare_upper: \result==0 ==> \lt_double((double)x,
      \mul_double((double)from_repr32(word),(double)from_repr32(word))); */
static int f32_sqrt_square_le(uint32_t word,float x) {
  double y=(double)bits_float(word);
  //@ ghost proof_sqrt_search_square(word,y);
  //@ ghost if(!(y*y<=(double)x)) proof_sqrt_search_upper(word,y,(double)x);
  return y*y<=(double)x;
}

/*@ assigns \nothing;
    ensures sqrt_ieee_value: same_value(\result,fp_sqrt32(x));
    ensures sqrt_nan_case: \is_NaN(x) ==> \is_NaN(\result);
    ensures sqrt_zero_case: \eq_float(x,(float)0.0) ==> same_float(\result,x);
    ensures sqrt_negative_case: !\is_NaN(x) && \sign(x)==\sign((float)-1.0) &&
      !\eq_float(x,(float)0.0) ==> \is_NaN(\result);
    ensures sqrt_positive_inf_case: \is_infinite(x) && \sign(x)==\sign((float)1.0) ==>
      same_float(\result,x); */
float f32_sqrt(float x) {
  uint32_t bits=float_bits(x),magnitude=bits&UINT32_C(0x7fffffff);
  //@ ghost proof_sqrt_magnitude_mod(bits);
  //@ ghost proof_sqrt_sign_bit(bits);
  //@ ghost proof_sqrt_word_zero(bits,x);
  //@ ghost proof_sqrt_word_sign(bits,x);
  //@ ghost proof_sqrt_word_nan(bits,x);
  //@ ghost proof_sqrt_word_inf(bits,x);
  if(magnitude>UINT32_C(0x7f800000)) return x+x;
  if(magnitude==0) return x;
  if(bits&UINT32_C(0x80000000)) return bits_float(UINT32_C(0x7fc00000));
  if(magnitude==UINT32_C(0x7f800000)) return x;
  //@ ghost proof_sqrt_search_initial(x);
  uint32_t lo=0,hi=UINT32_C(0x5f800000);
  /*@ loop invariant 0<=lo<hi<=1602224128;
      loop invariant sqrt_lower_square: \le_double(
        \mul_double((double)from_repr32(lo),(double)from_repr32(lo)),(double)x);
      loop invariant sqrt_upper_square: \lt_double((double)x,
        \mul_double((double)from_repr32(hi),(double)from_repr32(hi)));
      loop assigns lo,hi; loop variant hi-lo; */
  while(hi-lo>1) {
    uint32_t mid=(lo+hi)/2;
    if(f32_sqrt_square_le(mid,x)) lo=mid; else hi=mid;
  }
  double lower=(double)bits_float(lo),upper=(double)bits_float(hi);
  double midpoint=(lower+upper)*0.5;
  double square=midpoint*midpoint;
  if((double)x<square) return bits_float(lo);
  if((double)x>square) return bits_float(hi);
  return bits_float((lo&1)?hi:lo);
}
/*@ assigns \nothing; ensures \forall integer j; 0<=j<4 ==> same_value(\result.lane[j],fp_sqrt32(a.lane[j])); */
float32x4_t vsqrtq_f32(float32x4_t a) {
  float32x4_t r;
  /*@ loop invariant 0<=i<=4; loop invariant \forall integer j; 0<=j<i ==> same_value(r.lane[j],fp_sqrt32(a.lane[j])); loop assigns i,r.lane[0..3]; loop variant 4-i; */
  for(size_t i=0;i<4;i++) r.lane[i]=f32_sqrt(a.lane[i]);
  return r;
}
/*@ requires vl<=32; assigns \nothing; ensures \forall integer j; 0<=j<vl ==> same_value(\result.lane[j],fp_sqrt32(a.lane[j])); */
vfloat32m8_t __riscv_vfsqrt_v_f32m8(vfloat32m8_t a,size_t vl) {
  vfloat32m8_t r={{0}};
  /*@ loop invariant 0<=i<=vl; loop invariant \forall integer j; 0<=j<i ==> same_value(r.lane[j],fp_sqrt32(a.lane[j])); loop assigns i,r.lane[0..31]; loop variant vl-i; */
  for(size_t i=0;i<vl;i++) r.lane[i]=f32_sqrt(a.lane[i]);
  return r;
}

/*@ \wp::strategy SqrtSearchCaseSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy SqrtSearchCase:
      \tactic("Wp.cut",\incontext((R==0)||(R==1)),
        \param("case","CASES"),\param("clause",R==0),
        \children(SqrtSearchCaseSMT)),SqrtSearchCaseSMT;
    \wp::proof SqrtSearchCase: sqrt_lower_square,sqrt_upper_square;
*/
