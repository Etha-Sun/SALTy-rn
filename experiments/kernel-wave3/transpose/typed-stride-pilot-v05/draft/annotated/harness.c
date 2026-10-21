#include "spec.h"
int equivalent(size_t w,size_t h,size_t is,size_t os,const uint32_t *input,uint32_t *left,uint32_t *right) {
  test_neon(input,left,is*sizeof(uint32_t),os*sizeof(uint32_t),w,h);
  test_rvv(input,right,is*sizeof(uint32_t),os*sizeof(uint32_t),w,h);
  /*@ assert \forall integer c,r; 0<=c<w && 0<=r<h ==> left[c*os+r]==right[c*os+r]; */
  /*@ assert \forall integer c,r; 0<=c<w && h<=r<os ==> left[c*os+r]==right[c*os+r]; */
  /*@ assert \forall integer j; 0<=j<w*os ==> left[j]==right[j]; */
  /*@ loop invariant 0<=i<=w*os;
      loop assigns i;
      loop variant w*os-i;
  */
  for(size_t i=0;i<w*os;i++) if(left[i]!=right[i])return 0;
  return 1;
}

/*@ \wp::strategy RteLeaf: \prover("cvc5",30),\prover("z3",30);
    \wp::proof RteLeaf: __riscv_vsetvl_e32m8,__riscv_vle32_v_u32m8,proof_transpose_algebra,proof_transpose_subrange;
*/

/*@ \wp::strategy TransposeSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy TransposeFilter: \tactic("Wp.filter",\children(TransposeSMT)),TransposeSMT;
    \wp::strategy TransposeHavoc1:
      \tactic("Wp.havoc",\ingoal(memcpy(M,A,U,A,N)[P]),\children(TransposeFilter)),TransposeFilter;
    \wp::strategy TransposeHavoc2:
      \tactic("Wp.havoc",\ingoal(memcpy(M,A,U,A,N)[P]),\children(TransposeHavoc1)),TransposeHavoc1;
    \wp::strategy TransposeLoadInstance:
      \tactic("Wp.instance",\ingoal(M[shift_uint32(shiftfield_F5_lane(V),J)]),
        \when(Fact:(\forall integer K; C ==> A[shift_uint32(shiftfield_F5_lane(V),K)]==B[shift_uint32(P,E)])),
        \select(Fact),\param("P1",J),\children(TransposeFilter)),TransposeFilter;
    \wp::strategy TransposeStoreInstance:
      \tactic("Wp.instance",\ingoal(M[shift_uint32(shiftfield_F5_lane(V),J)]),
        \when(Fact:(\forall integer K; C ==> A[shift_uint32(P,E)]==B[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(TransposeLoadInstance)),TransposeLoadInstance;
    \wp::strategy TransposeSep:
      \tactic("Wp.unfold",\ingoal(separated(P,N,Q,K)),\children(TransposeFilter)),TransposeFilter;
    \wp::strategy TransposeSepBoth:
      \tactic("Wp.unfold",\incontext(H:separated(P,N,Q,K)),\select(H),\children(TransposeSep)),TransposeSep;
    \wp::proof TransposeFilter: transpose_input_index,transpose_stride_range,transpose_stride_quotient,transpose_stride_signed,transpose_store_span;
    \wp::proof TransposeSepBoth: transpose_original_separation,transpose_input_output_separated,transpose_vector_output_separated,ps_subrange;
    \wp::proof TransposeHavoc2: transpose_input_frame,transpose_vector_frame;
    \wp::proof TransposeStoreInstance: transpose_load_origin;
*/

/*@ \wp::strategy TransposeExactIndex:
      \tactic("Wp.instance",\goal(((J+A-B)*S)==((J*T)+U)),
        \when(Fact:(\forall integer K; C ==> ((K+A-B)*S)==((K*T)+U))),
        \select(Fact),\param("P1",J),\children(TransposeFilter)),TransposeFilter;
    \wp::strategy TransposeClearIndex:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(TransposeClearIndex)),TransposeExactIndex;
    \wp::strategy TransposePointFrame:
      \tactic("Wp.instance",\ingoal(M[shift_uint32(shiftfield_F5_lane(V),J)]),
        \when(Fact:(\forall integer K; C ==> M[shift_uint32(shiftfield_F5_lane(V),K)]==N[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(TransposeStoreInstance)),TransposeStoreInstance;
    \wp::strategy TransposeClearPoint:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(TransposeClearPoint)),TransposePointFrame;
    \wp::strategy TransposeDropCurrentPoint:
      \tactic("Wp.clear",\when(Fact:(\forall integer K; C ==> M[shift_uint32(P,E)]==M[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\children(TransposeAllCurrentPoint)),TransposeFilter;
    \wp::strategy TransposeAllCurrentPoint:
      \tactic("Wp.instance",\ingoal((J+A-B)*S),\when(0<=J),
        \when(Fact:(\forall integer K; C ==> M[shift_uint32(P,E)]==M[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(TransposeDropCurrentPoint)),TransposeFilter;
    \wp::strategy TransposeClearRow:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(TransposeClearRow)),TransposeAllCurrentPoint;
    \wp::proof TransposeClearIndex: transpose_output_index;
    \wp::proof TransposeClearPoint: transpose_store_point,transpose_load_point;
    \wp::proof TransposeClearRow: integration_transpose_row;
    \wp::proof TransposeFilter: pa_bounds,pa_stride,ps_original,ps_bounds;
*/

/*@ \wp::strategy EntryLeaf: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy EntryUnfold:
      \tactic("Wp.unfold",\ingoal(shift_uint32(P,I)),\children(EntryUnfold)),
      \tactic("Wp.unfold",\incontext(shift_uint32(P,I)),\children(EntryUnfold)),EntryLeaf;
    \wp::strategy EntryHeapClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer K; _)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:valid_rd(M,P,N)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:valid_rw(M,P,N)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:separated(P,N,Q,K)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:linked(M)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:framed(M)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_sint32_chunk(M)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_uint32_chunk(M)),\select(Fact),\children(EntryHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_uint64_chunk(M)),\select(Fact),\children(EntryHeapClear)),EntryUnfold;
    \wp::proof EntryHeapClear: pilot_outer_input_pointer,pilot_outer_output_pointer,pilot_inner_input_pointer,pilot_inner_output_pointer,pilot_input_advance;
*/


/*@ \wp::strategy RteUnfold:
      \tactic("Wp.unfold",\ingoal(shift_uint32(P,I)),\children(RteUnfold)),
      \tactic("Wp.unfold",\incontext(shift_uint32(P,I)),\children(RteUnfold)),RteLeaf;
    \wp::strategy RteHeapClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer K; _)),\select(Fact),\children(RteHeapClear)),
      \tactic("Wp.clear",\when(Fact:framed(M)),\select(Fact),\children(RteHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_sint64_chunk(M)),\select(Fact),\children(RteHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_uint32_chunk(M)),\select(Fact),\children(RteHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_uint64_chunk(M)),\select(Fact),\children(RteHeapClear)),RteUnfold;
    \wp::strategy RteStart:
      \tactic("Wp.clear",\goal(valid_rw(M,P,1)),\when(Fact:(\forall integer K; _)),\select(Fact),\children(RteHeapClear)),\prover(1);
*/

/*@ \wp::strategy StoreFootStart:
      \tactic("Wp.clear",\ingoal(included(P,N,Q,S)),\when(Fact:(\forall integer K; _)),\select(Fact),\children(RteHeapClear)),\prover(1);
    \wp::strategy StoreValueStart:
      \tactic("Wp.instance",\goal(A[shift_uint32(P,J*Q)]==A[shift_uint32(V,J)]),
        \ingoal(to_uint64(I*to_uint64(S))),
        \when(Fact:(\forall integer K; C ==> B[shift_uint32(P,K*Q)]==B[shift_uint32(V,K)])),
        \select(Fact),\param("P1",J),\children(ValueHeapClear)),\prover(1);
    \wp::strategy StorePaddingStart:
      \tactic("Wp.instance",\goal(A[shift_uint32(P,J)]==B[shift_uint32(P,J)]),
        \ingoal(to_uint64(I*to_uint64(S))),
        \when(Fact:(\forall integer K; C ==> X[shift_uint32(P,K)]==Y[shift_uint32(P,K)])),
        \select(Fact),\param("P1",J),\children(RteHeapClear)),\prover(1);
    \wp::strategy StoreDispatch: StoreValueStart,StorePaddingStart,RteStart,StoreFootStart,RteLeaf;
    \wp::proof StoreDispatch: __riscv_vsse32_v_u32m8;

*/

/*@ \wp::strategy ValueArrayOne:
      \tactic("Wp.array",\ingoal(Read:M[W[V]][X]),\select(Read),\children(RteUnfold)),RteUnfold;
    \wp::strategy ValueArrayTwo:
      \tactic("Wp.array",\ingoal(Read:M[W[V]][X]),\select(Read),\child("Same Indices",RteUnfold),\child("Diff Indices",ValueArrayOne)),RteUnfold;
    \wp::strategy ValueHeapClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer K; _)),\select(Fact),\children(ValueHeapClear)),
      \tactic("Wp.clear",\when(Fact:framed(M)),\select(Fact),\children(ValueHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_sint64_chunk(M)),\select(Fact),\children(ValueHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_uint32_chunk(M)),\select(Fact),\children(ValueHeapClear)),
      \tactic("Wp.clear",\when(Fact:is_uint64_chunk(M)),\select(Fact),\children(ValueHeapClear)),ValueArrayTwo;
*/

/*@ \wp::strategy LoadValidLeaf: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy LoadValidUnfold:
      \tactic("Wp.unfold",\ingoal(shift_uint32(P,I)),\children(LoadValidUnfold)),
      \tactic("Wp.unfold",\incontext(shift_uint32(P,I)),\children(LoadValidUnfold)),LoadValidLeaf;
    \wp::strategy LoadValidClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(LoadValidClear)),
      \tactic("Wp.clear",\when(Fact:(\forall integer K; _)),\select(Fact),\children(LoadValidClear)),
      \tactic("Wp.clear",\when(Fact:framed(M)),\select(Fact),\children(LoadValidClear)),
      \tactic("Wp.clear",\when(Fact:is_sint32_chunk(M)),\select(Fact),\children(LoadValidClear)),
      \tactic("Wp.clear",\when(Fact:is_sint64_chunk(M)),\select(Fact),\children(LoadValidClear)),
      \tactic("Wp.clear",\when(Fact:is_uint32_chunk(M)),\select(Fact),\children(LoadValidClear)),
      \tactic("Wp.clear",\when(Fact:is_uint64_chunk(M)),\select(Fact),\children(LoadValidClear)),LoadValidUnfold;
*/
/*@ \wp::strategy LoadCallerStart:
      \tactic("Wp.unfold",\goal(valid_rd(M,P,N)),\ingoal(Shift:shift_uint32(Q,K)),\select(Shift),\children(LoadValidClear)),\prover(1);
    \wp::strategy StoreCallerStart:
      \tactic("Wp.unfold",\goal(valid_rw(M,P,N)),\ingoal(Shift:shift_uint32(Q,K)),\select(Shift),\children(LoadValidClear)),
      \tactic("Wp.clear",\ingoal(V*S<=9223372036854775807),\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(EntryHeapClear)),\prover(1);
    \wp::proof LoadCallerStart: integration_input_allocation,__riscv_vle32_v_u32m8;
    \wp::proof StoreCallerStart: __riscv_vsse32_v_u32m8;
*/
