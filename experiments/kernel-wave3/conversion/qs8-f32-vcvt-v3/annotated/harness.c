#include "spec.h"
int equivalent(size_t n, const int8_t *input, float *left, float *right, const struct xnn_qs8_f32_cvt_params* params) {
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

/*@ \wp::strategy ConvSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy ConvFilter: \tactic("Wp.filter",\children(ConvSMT)),ConvSMT;
    \wp::strategy ConvPrefixInstance:
    \tactic("Wp.instance",\ingoal(P_same_value(V[J],T)),
      \when(Fact:(\forall integer K; 0<=K && K<N ==> P_same_value(V[K],E))),
      \select(Fact),\param("P1",J),\children(ConvSMT)),ConvSMT;
    \wp::strategy ConvPrefixPoint:
    \tactic("Wp.cut",\ingoal(P_same_value(V[J],T)),
      \incontext(P_same_value(V[I],L_qcvt(X,Z,S))),\incontext(is_uint64(I)),
      \param("case","CASES"),\param("clause",J==I),\children(ConvPrefixInstance)),ConvPrefixInstance;
    \wp::strategy ConvFloatInstance:
    \tactic("Wp.instance",\ingoal(P_same_float(V[J],T)),
      \when(Fact:(\forall integer K; 0<=K && K<N ==> P_same_float(V[K],E))),
      \select(Fact),\param("P1",J),\children(ConvSMT)),ConvSMT;
    \wp::strategy ConvFloatPoint:
    \tactic("Wp.cut",\ingoal(P_same_float(V[J],T)),
      \incontext(P_same_float(V[I],C)),\incontext(is_uint64(I)),
      \param("case","CASES"),\param("clause",J==I),\children(ConvFloatInstance)),ConvFloatInstance;
    \wp::strategy ConvMemoryInstance:
    \tactic("Wp.instance",\ingoal(P_same_value(M[shift_float32(P,J)],T)),
      \when(Fact:(\forall integer K; 0<=K && K<N ==> P_same_value(M[shift_float32(P,K)],E))),
      \select(Fact),\param("P1",J),\children(ConvSMT)),ConvSMT;
    \wp::strategy ConvMemoryPoint:
    \tactic("Wp.cut",\ingoal(P_same_value(M[shift_float32(P,J)],T)),
      \incontext(P_same_value(M[shift_float32(P,I)],L_qcvt(X,Z,S))),\incontext(is_uint64(I)),
      \param("case","CASES"),\param("clause",J==I),\children(ConvMemoryInstance)),ConvMemoryInstance;
    \wp::strategy ConvTailBit4:
    \tactic("Wp.cut",\incontext(bit_test(B,2)),\param("case","CASES"),\param("clause",4<=B),\children(ConvFilter)),ConvFilter;
    \wp::proof ConvPrefixPoint: qs8_values_prefix_1,qs8_values_prefix_2,qs8_values_prefix_3,qs8_values_prefix_4,qs8_values_prefix_5;
    \wp::proof ConvMemoryPoint: qs8_memory_prefix_1,qs8_memory_prefix_2,qs8_memory_prefix_3,qs8_memory_prefix_4,qs8_memory_prefix_5,qs8_memory_prefix_6,qs8_memory_prefix_7,qs8_memory_prefix_8;
    \wp::proof ConvFloatPoint: qs8_converted_prefix;
    \wp::proof ConvFloatInstance: qs8_rvv_converted;
    \wp::proof ConvPrefixInstance: qs8_rvv_result;
    \wp::proof ConvTailBit4: qs8_tail_after4_values;
    \wp::proof ConvFilter: qs8_index_1_upper,qs8_index_1_base,qs8_index_1_exact,qs8_values_point_1,qs8_index_2_upper,qs8_index_2_base,qs8_index_2_middle,qs8_index_2_exact,qs8_values_point_2,qs8_index_3_upper,qs8_index_3_base,qs8_index_3_exact,qs8_values_point_3,qs8_index_4_upper,qs8_index_4_base,qs8_index_4_middle,qs8_index_4_exact,qs8_values_point_4,qs8_memory_point_1,qs8_memory_point_2,qs8_memory_point_3,qs8_memory_point_4,qs8_memory_point_5,qs8_final_point_neon,qs8_index_5_upper,qs8_index_5_base,qs8_index_5_exact,qs8_values_point_5,qs8_memory_point_6,qs8_final_point_rvv,qs8_eval_input,qs8_eval_scale,qs8_eval_product,qs8_eval_result,qs8_transport_same,qs8_transport_value,qs8_transport_result,qs8_tail_after4_index,qs8_tail2_values,qs8_tail1_values,qs8_tail1_index,qs8_center_source_point,qs8_convert_source_point,qs8_converted_point;
*/

/*@ \wp::proof ConvFilter: qs8_rvv_centered; */
