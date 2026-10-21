/*
struct xnn_f32_default_params {
  char _;  // Dummy member variable to comply with the C standard
};
*/

void test_neon(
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

   
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    float32x4_t vx = vld1q_f32(input); input += 4;
    float32x4_t vy = vsqrtq_f32(vx);
    proof_sqrt4_input(input-4,vx,vy);
     
Unary4: ;
    vst1q_f32(output, vy);
     
    for(size_t k=0;k<(total-batch/4)+(4);k++) {
       
       
       
      if(k<(total-batch/4)) {
         
         
         
      } else {
         
         
      }
       
    }
     output += 4;
  }
  
  proof_f32_tail_bits(batch);
  if (batch != 0) {
    float32x4_t vx = vld1q_f32(input);
    float32x4_t vy = vsqrtq_f32(vx);
    float32x2_t vy_lo = vget_low_f32(vy);
    if (batch & (2 * sizeof(float))) {
      proof_sqrt2_input(input,vx,vy,vy_lo);
       
Unary2: ;
    vst1_f32(output, vy_lo);
     
    for(size_t k=0;k<(total-batch/4)+(2);k++) {
       
       
       
      if(k<(total-batch/4)) {
         
         
         
      } else {
         
         
      }
       
    }
     output += 2;
      vy_lo = vget_high_f32(vy);
    }
     
    if (batch & (1 * sizeof(float))) {
      
       
       
       
       
      
      if ((batch & 8) == 0)
        proof_sqrt_point(vx.lane[0],input[0],vy.lane[0]);
      else
        proof_sqrt_point(vx.lane[2],input[2],vy.lane[2]);
      
       
       
       
       
       
Unary1: ;
    vst1_lane_f32(output, vy_lo, 0);
     
    for(size_t k=0;k<(total-1)+(1);k++) {
       
       
       
      if(k<(total-1)) {
         
         
         
         
         
      } else {
         
         
         
         
      }
       
      proof_sqrt_prefix_extend(i_base,o_base,k);
    }
    
    }
  }
   
}

 

 

 
