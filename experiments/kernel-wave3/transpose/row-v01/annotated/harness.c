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

/*@ \wp::strategy TransposeSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy TransposeFilter: \tactic("Wp.filter",\children(TransposeSMT)),TransposeSMT;
    \wp::strategy TransposeArray:
      \tactic("Wp.array",\ingoal(A[I[V]][J]),\children(TransposeFilter)),TransposeFilter;
    \wp::proof TransposeFilter: transpose_output_index,transpose_input_index,integration_transpose_row;
    \wp::proof TransposeArray: transpose_store_point,transpose_load_point;
*/
