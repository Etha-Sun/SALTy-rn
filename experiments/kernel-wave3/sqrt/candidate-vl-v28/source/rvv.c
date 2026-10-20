void test_rvv(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* unused_params)
{
  //@ ghost const float *i_base=input;
  //@ ghost float *o_base=output;
  //@ ghost size_t total=batch/sizeof(float);
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t n = batch / sizeof(float);
  /*@ loop invariant 0<=n<=total;
      loop invariant input==i_base+(total-n);
      loop invariant output==o_base+(total-n);
      loop invariant \valid(output+(0..n-1));
      loop invariant integration_output_allocation: \valid(o_base+(0..total-1));
      loop invariant integration_input_allocation: \valid_read(i_base+(0..total+2));
      loop invariant \forall integer j; 0<=j<total-n ==> same_value(o_base[j],fp_sqrt32(i_base[j]));
      loop assigns n,input,output,o_base[0..total-1]; loop variant n; */
  while (n > 0) {
    size_t vl = __riscv_vsetvl_e32m8(n);
    //@ assert vl == (n<RVV_CAP ? n : RVV_CAP);
    //@ assert 0<vl && vl<=n && vl<=RVV_CAP;
    vfloat32m8_t vx = __riscv_vle32_v_f32m8(input, vl);
    vfloat32m8_t vy = __riscv_vfsqrt_v_f32m8(vx, vl);
    /*@ assert \forall integer j; 0<=j<vl ==> same_float(vx.lane[j],i_base[total-n+j]); */
    //@ ghost proof_sqrtvl_input(input,vx,vy,vl);
    /*@ assert sqrt_rvv_values: \forall integer j; 0<=j<vl ==> same_value(vy.lane[j],fp_sqrt32(i_base[total-n+j])); */
    //@ ghost UnaryVL: ;
    __riscv_vse32_v_f32m8(output, vy, vl);/*@ ghost
    /@ loop invariant 0<=k<=(total-n)+(vl);
       loop invariant sqrt_rvv_prefix: \forall integer j; 0<=j<k ==> same_value(o_base[j],fp_sqrt32(i_base[j]));
       loop assigns k; loop variant (total-n)+(vl)-k; @/
    for(size_t k=0;k<(total-n)+(vl);k++) {
      /@ assert \valid_read(i_base+k); @/
      /@ assert \separated(i_base+k,o_base+((total-n)..(total-n)+(vl)-1)); @/
      /@ assert same_float(i_base[k],\at(i_base[\at(k,Here)],UnaryVL)); @/
      if(k<(total-n)) {
        /@ assert \valid_read(o_base+k); @/
        /@ assert \separated(o_base+k,o_base+((total-n)..(total-n)+(vl)-1)); @/
        /@ assert same_float(o_base[k],\at(o_base[\at(k,Here)],UnaryVL)); @/
      } else {
        /@ assert 0<=k-(total-n)<(vl); @/
        /@ assert same_value(vy.lane[k-(total-n)],fp_sqrt32(i_base[k])); @/
        /@ assert sqrt_rvv_store: same_float(o_base[k],vy.lane[k-(total-n)]); @/
      }
      /@ assert same_value(o_base[k],fp_sqrt32(i_base[k])); @/
    }
    */
    input += vl;
    output += vl;
    n -= vl;
  }
  /*@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],fp_sqrt32(i_base[j])); */
}