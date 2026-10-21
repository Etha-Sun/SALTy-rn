void test_rvv(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* unused_params)
{
  const float *i_base=input;
  float *o_base=output;
  size_t total=batch/sizeof(float);
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t n = batch / sizeof(float);
   
  while (n > 0) {
    size_t vl = __riscv_vsetvl_e32m8(n);
    
    
    vfloat32m8_t vx = __riscv_vle32_v_f32m8(input, vl);
    vfloat32m8_t vy = __riscv_vfsqrt_v_f32m8(vx, vl);
     
    proof_sqrtvl_input(input,vx,vy,vl);
     
    UnaryVL: ;
    __riscv_vse32_v_f32m8(output, vy, vl);
     
    for(size_t k=0;k<(total-n)+(vl);k++) {
       
       
       
      if(k<(total-n)) {
         
         
         
      } else {
         
         
         
      }
       
    }
    
    input += vl;
    output += vl;
    n -= vl;
  }
   
}