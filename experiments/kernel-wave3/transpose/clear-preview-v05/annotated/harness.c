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

/*@ \wp::strategy TransposeSMT: \prover(1);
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

/*@ \wp::strategy PreviewStop: \prover(1);
    \wp::strategy PreviewIndex:
      \tactic("Wp.instance",\goal(((J+A-B)*S)==((J*T)+U)),
        \when(Fact:(\forall integer K; C ==> ((K+A-B)*S)==((K*T)+U))),
        \select(Fact),\param("P1",J),\children(PreviewStop)),PreviewStop;
    \wp::strategy PreviewClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(PreviewClear)),PreviewIndex;
    \wp::proof PreviewClear: transpose_output_index;
*/

/*@ \wp::strategy PreviewRowStore:
      \tactic("Wp.instance",\ingoal(M[shift_uint32(shiftfield_F5_lane(V),J)]),
        \when(Fact:(\forall integer K; C ==> M[shift_uint32(Q,E)]==M[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(PreviewStop)),PreviewStop;
    \wp::strategy PreviewRowLoad:
      \tactic("Wp.instance",\goal(M[shift_uint32(P,L+J)]==M[shift_uint32(Q,R+((J+A-B)*S)-T)]),
        \when(Fact:(\forall integer K; C ==> M[shift_uint32(P,L+K)]==M[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(PreviewRowStore)),PreviewRowStore;
    \wp::strategy PreviewRowClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(PreviewRowClear)),PreviewRowLoad;
    \wp::strategy PreviewPointFrame:
      \tactic("Wp.instance",\ingoal(M[shift_uint32(shiftfield_F5_lane(V),J)]),
        \when(Fact:(\forall integer K; C ==> M[shift_uint32(shiftfield_F5_lane(V),K)]==N[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(TransposeStoreInstance)),TransposeStoreInstance;
    \wp::strategy PreviewPointClear:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(PreviewPointClear)),PreviewPointFrame;
    
    \wp::proof PreviewPointClear: transpose_store_point,transpose_load_point;
*/

/*@ \wp::strategy PreviewDropPoint:
      \tactic("Wp.clear",\when(Fact:(\forall integer K; C ==> M[shift_uint32(P,E)]==M[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\children(PreviewAllPoint)),PreviewStop;
    \wp::strategy PreviewAllPoint:
      \tactic("Wp.instance",\ingoal((J+A-B)*S),\when(0<=J),
        \when(Fact:(\forall integer K; C ==> M[shift_uint32(P,E)]==M[shift_uint32(shiftfield_F5_lane(V),K)])),
        \select(Fact),\param("P1",J),\children(PreviewDropPoint)),PreviewStop;
    \wp::strategy PreviewRowClearV5:
      \tactic("Wp.clear",\when(Fact:(\forall integer C,R; _)),\select(Fact),\children(PreviewRowClearV5)),PreviewAllPoint;
    \wp::proof PreviewRowClearV5: integration_transpose_row;
*/
