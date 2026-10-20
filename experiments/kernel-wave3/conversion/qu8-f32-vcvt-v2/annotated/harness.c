#include "spec.h"
int equivalent(size_t n, const uint8_t *input, float *left, float *right, const struct xnn_qu8_f32_cvt_params* params) {
  test_neon(n,input,left,params);
  /*@ assert \forall integer j; 0<=j<n ==> same_value(left[j],qcvt(input[j],params->scalar.zero_point,params->scalar.scale)); */
  //@ ghost BeforeSecond: ;
  test_rvv(n,input,right,params);
  /*@ ghost
  /@ loop invariant 0<=k<=n;
     loop invariant \forall integer j; 0<=j<k ==> same_value(left[j],right[j]);
     loop assigns k; loop variant n-k; @/
  for(size_t k=0;k<n;k++) {
    /@ assert same_float(left[k],\at((left)[\at(k,Here)],BeforeSecond)); @/
    /@ assert \valid_read(&params->scalar.scale); @/
    /@ assert \separated(&params->scalar.scale,right+(0..n-1)); @/
    /@ assert same_float(params->scalar.scale,\at((&params->scalar.scale)[\at(0,Here)],BeforeSecond)); @/
    /@ assert input[k]==\at((input)[\at(k,Here)],BeforeSecond); @/
    /@ assert params->scalar.zero_point==\at(params->scalar.zero_point,BeforeSecond); @/
    /@ assert same_value(\at((left)[\at(k,Here)],BeforeSecond),qcvt(input[k],params->scalar.zero_point,\at((&params->scalar.scale)[\at(0,Here)],BeforeSecond))); @/
    /@ assert same_value(qcvt(input[k],params->scalar.zero_point,\at((&params->scalar.scale)[\at(0,Here)],BeforeSecond)),qcvt(input[k],params->scalar.zero_point,params->scalar.scale)); @/
    /@ assert same_value(left[k],qcvt(input[k],params->scalar.zero_point,params->scalar.scale)); @/
    /@ assert same_value(right[k],qcvt(input[k],params->scalar.zero_point,params->scalar.scale)); @/
    proof_qcvt_join(left[k],right[k],input[k],params->scalar.zero_point,params->scalar.scale);
  }
  */
  /*@ assert \forall integer j; 0<=j<n ==> same_value(left[j],right[j]); */
  /*@ loop invariant 0<=i<=n; loop invariant output_same: i<n ==> same_value(left[i],right[i]); loop assigns i; loop variant n-i; */
  for(size_t i=0;i<n;i++) if(!(left[i]==right[i] || (left[i]!=left[i] && right[i]!=right[i])))return 0;
  return 1;
}

/*@ \wp::strategy Qu8PrefixSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy Qu8PrefixInstance:
    \tactic("Wp.instance",
      \ingoal(P_same_value(V[J],T)),
      \when(Fact:(\forall integer K; 0<=K && K<N ==> P_same_value(V[K],E))),
      \select(Fact),\param("P1",J),\children(Qu8PrefixSMT)),Qu8PrefixSMT;
    \wp::strategy Qu8FilteredSMT: \tactic("Wp.filter",\children(Qu8PrefixSMT)),Qu8PrefixSMT;
    \wp::strategy Qu8PrefixPoint:
    \tactic("Wp.cut",
      \ingoal(P_same_value(V[J],T)),
      \incontext(P_same_value(V[I],L_qcvt(X,Z,S))),
      \incontext(is_uint64(I)),
      \param("case","CASES"),\param("clause",J==I),
      \children(Qu8PrefixInstance)),Qu8PrefixInstance;
    \wp::proof Qu8FilteredSMT: qu8_rvv_centered,qu8_rvv_converted,qu8_tail2_values,qu8_tail1_values;
    \wp::proof Qu8PrefixInstance: qu8_rvv_result;
    \wp::proof Qu8PrefixPoint: qu8_neon_high_prefix,qu8_rvv_prefix;
*/

/*@ \wp::strategy Qu8FloatPrefixInstance:
    \tactic("Wp.instance",\ingoal(P_same_float(V[J],T)),
      \when(Fact:(\forall integer K; 0<=K && K<N ==> P_same_float(V[K],E))),
      \select(Fact),\param("P1",J),\children(Qu8PrefixSMT)),Qu8PrefixSMT;
    \wp::strategy Qu8FloatPrefixPoint:
    \tactic("Wp.cut",\ingoal(P_same_float(V[J],T)),
      \incontext(P_same_float(V[I],C)),
      \incontext(is_uint64(I)),\param("case","CASES"),\param("clause",J==I),
      \children(Qu8FloatPrefixInstance)),Qu8FloatPrefixInstance;
    \wp::strategy Qu8TailBit4:
    \tactic("Wp.cut",\incontext(bit_test(B,2)),
      \param("case","CASES"),\param("clause",4<=B),
      \children(Qu8FilteredSMT)),Qu8FilteredSMT;
    \wp::proof Qu8TailBit4: qu8_tail_after4_values;
    \wp::proof Qu8FloatPrefixPoint: qu8_converted_prefix;
    \wp::proof Qu8FloatPrefixInstance: qu8_rvv_converted;
    \wp::proof Qu8FilteredSMT: qu8_loaded_point,qu8_extended_point,qu8_modular_point,qu8_signed_point,qu8_center_lemma_point,qu8_center_lane,qu8_center_source_point,qu8_convert_source_point,qu8_converted_point;
*/

/*@ \wp::proof Qu8FilteredSMT: qu8_lane_index_lower,qu8_lane_index_upper,qu8_lane_base_exact,qu8_lane_index_exact,qu8_center_modular,qu8_transport_result,qu8_transport_same,qu8_transport_value,qu8_tail1_index; */

/*@
    \wp::strategy Qu8MemoryInstance:
    \tactic("Wp.instance",\ingoal(P_same_value(M[shift_float32(P,J)],T)),
      \when(Fact:(\forall integer K; 0<=K && K<N ==> P_same_value(M[shift_float32(P,K)],E))),
      \select(Fact),\param("P1",J),\children(Qu8PrefixSMT)),Qu8PrefixSMT;
    \wp::strategy Qu8MemoryPoint:
    \tactic("Wp.cut",\ingoal(P_same_value(M[shift_float32(P,J)],T)),
      \incontext(P_same_value(M[shift_float32(P,I)],L_qcvt(X,Z,S))),\incontext(is_uint64(I)),
      \param("case","CASES"),\param("clause",J==I),\children(Qu8MemoryInstance)),Qu8MemoryInstance;
    \wp::proof Qu8MemoryPoint: qu8_final_memory_prefix;
    \wp::proof Qu8FilteredSMT: qu8_final_memory_point;
*/
