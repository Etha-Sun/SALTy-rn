#include "spec.h"

int equivalent(size_t n,const float *input,float *left,float *right) {
  struct xnn_f32_default_params params={0};
  test_neon(n*sizeof(float),input,left,&params);
  /*@ assert \forall integer j; 0<=j<n ==> same_value(left[j],fp_sqrt32(input[j])); */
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
      /@ assert same_float(left[k],\at(left[\at(k,Here)],UnarySecond)); @/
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
