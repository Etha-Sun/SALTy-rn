#include "spec.h"

int equivalent(size_t n,const float *input,float *left,float *right) {
  struct xnn_f32_default_params params={0};
  test_neon(n*sizeof(float),input,left,&params);
  test_rvv(n*sizeof(float),input,right,&params);
  //@ ghost proof_join_all(input, left, right, n);
  /*@ loop invariant 0<=i<=n; loop assigns i; loop variant n-i; */
  for(size_t i=0;i<n;i++) {
    /*@ assert same_value(left[i],right[i]); */
    if (!(left[i]==right[i] || (left[i]!=left[i] && right[i]!=right[i]))) return 0;
  }
  return 1;
}

/*@ \wp::strategy RoundPointSMT: \prover("z3","cvc5",30);
    \wp::strategy RoundOperand0:
      \tactic("Wp.instance",
        \when(Fact:(\forall integer K; (0<=K && K<=1) ==> P_same_value(A,B))),
        \select(Fact),\param("P1",0),\children(RoundPointSMT)),RoundPointSMT;
    \wp::strategy RoundOperand1:
      \tactic("Wp.instance",
        \when(Fact:(\forall integer K; (0<=K && K<=1) ==> P_same_value(A,B))),
        \select(Fact),\param("P1",1),\children(RoundPointSMT)),RoundPointSMT;
    \wp::proof RoundOperand0: round_vget2_operand_0;
    \wp::proof RoundOperand1: round_vget2_operand_1;
*/
