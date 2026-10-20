#include "spec.h"

int equivalent(size_t n,const float *input,float *left,float *right) {
  struct xnn_f32_default_params params={0};
  /*@ assert sqrt_count_cast: ((size_t)(4*n))/4==n; */
  test_neon(n*sizeof(float),input,left,&params);
  /*@ assert sqrt_neon_result: \forall integer j; 0<=j<n ==> same_value(left[j],fp_sqrt32(input[j])); */
  //@ ghost UnarySecond: ;
  test_rvv(n*sizeof(float),input,right,&params);
  /*@ ghost
    /@ loop invariant 0<=k<=n;
       loop invariant \forall integer j; 0<=j<k ==> same_value(left[j],right[j]);
       loop assigns k; loop variant n-k; @/
    for(size_t k=0;k<n;k++) {
      /@ assert \valid_read(left+k) && \valid_read(input+k); @/
      /@ assert \separated(left+k,right+(0..n-1)); @/
      /@ assert \separated(input+k,right+(0..n-1)); @/
      /@ assert sqrt_left_frame: same_float(left[k],\at(left[\at(k,Here)],UnarySecond)); @/
      /@ assert same_float(input[k],\at(input[\at(k,Here)],UnarySecond)); @/
      proof_sqrt_join(left[k],right[k],input[k]);
      /@ assert sqrt_harness_point: same_value(left[k],right[k]); @/
    }
  */
  /*@ assert sqrt_harness_all: \forall integer j; 0<=j<n ==> same_value(left[j],right[j]); */
  /*@ loop invariant 0<=i<=n; loop assigns i; loop variant n-i; */
  for(size_t i=0;i<n;i++) {
    if (!(left[i]==right[i] || (left[i]!=left[i] && right[i]!=right[i]))) return 0;
  }
  return 1;
}

/*@ \wp::strategy SqrtHarnessPoint:
      \tactic("Wp.instance",
        \ingoal(P_same_value(repr_decode32(read_uint32(M,shift_float32(P,IL))),
          repr_decode32(read_uint32(M,shift_float32(Q,IR))))),
        \incontext(H:(\forall integer J; _ ==>
          P_same_value(repr_decode32(read_uint32(M,shift_float32(P,J))),
            repr_decode32(read_uint32(M,shift_float32(Q,J)))))),
        \select(H),\param("P1",IR),\children(SqrtPrefixPointSMT)),SqrtPrefixPointSMT;
*/

/*@ \wp::strategy SqrtMainSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy SqrtMainExitRewrite:
      \tactic("Wp.TacRewrite.Left",\ingoal(memcpy(M,P,U,P,4*K)),
        \incontext(E:K==N),\select(E),\children(SqrtHarnessPoint)),SqrtHarnessPoint;
    \wp::strategy SqrtMainExit:
      \tactic("Wp.cut",\ingoal(memcpy(M,P,U,P,4*K)),
        \incontext(K<=N),\incontext(N<=K),\param("clause",K==N),
        \children(SqrtMainExitRewrite)),SqrtMainExitRewrite;
    \wp::proof SqrtMainExit: sqrt_harness_all;
*/
