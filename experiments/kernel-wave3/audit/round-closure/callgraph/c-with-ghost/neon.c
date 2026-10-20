/*
struct xnn_f32_default_params {
  char _;  // Dummy member variable to comply with the C standard
};
*/

void test_neon(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params) XNN_OOB_READS
{
  const float *i_base=input;
  float *o_base=output;
  size_t total=batch/sizeof(float);
  float32x4_t vrndabsx_pre4;
#line 13 "./neon.c"
  assert(batch != 0);
#line 14 "./neon.c"
  assert(batch % sizeof(float) == 0);
#line 15 "./neon.c"
  assert(input != NULL);
#line 16 "./neon.c"
  assert(output != NULL);

  const float32x4_t vmagic_number = vreinterpretq_f32_u32(vmovq_n_u32(UINT32_C(0x4B000000)));
   
   
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    const float32x4_t vx0123 = vld1q_f32(input); input += 4;

    const float32x4_t vabsx0123 = vabsq_f32(vx0123);
    uint32x4_t vrndmask0123 = vcaltq_f32(vmagic_number, vx0123);

    float32x4_t vrndabsx0123 = vaddq_f32(vabsx0123, vmagic_number);

    vrndmask0123 = vorrq_u32(vrndmask0123, vmovq_n_u32(UINT32_C(0x80000000)));
    vrndabsx_pre4 = vrndabsx0123;

    vrndabsx0123 = vsubq_f32(vrndabsx0123, vmagic_number);

    const float32x4_t vy0123 = vbslq_f32(vrndmask0123, vx0123, vrndabsx0123);
     proof_neon_lane(vx0123.lane[0],i_base[total-batch/4+0],vabsx0123.lane[0],vmagic_number.lane[0],vrndmask0123.lane[0],vrndabsx_pre4.lane[0],vrndabsx0123.lane[0],vy0123.lane[0]);
        proof_neon_lane(vx0123.lane[1],i_base[total-batch/4+1],vabsx0123.lane[1],vmagic_number.lane[1],vrndmask0123.lane[1],vrndabsx_pre4.lane[1],vrndabsx0123.lane[1],vy0123.lane[1]);
        proof_neon_lane(vx0123.lane[2],i_base[total-batch/4+2],vabsx0123.lane[2],vmagic_number.lane[2],vrndmask0123.lane[2],vrndabsx_pre4.lane[2],vrndabsx0123.lane[2],vy0123.lane[2]);
        proof_neon_lane(vx0123.lane[3],i_base[total-batch/4+3],vabsx0123.lane[3],vmagic_number.lane[3],vrndmask0123.lane[3],vrndabsx_pre4.lane[3],vrndabsx0123.lane[3],vy0123.lane[3]); 

    vst1q_f32(output, vy0123); output += 4;
    proof_store4_join(i_base, o_base, vy0123, total-batch/4);
    proof_output_range4(i_base, o_base, total-batch/4);
  }
  
  proof_f32_tail_bits(batch);
  if XNN_UNLIKELY(batch != 0) {
    size_t off = total-batch/4;
     
     
     
     
     
     
    const float32x4_t vx = vld1q_f32(input);
    const float32x4_t vabsx = vabsq_f32(vx);
    uint32x4_t vrndmask = vcaltq_f32(vmagic_number, vx);
    float32x4_t vrndabsx = vaddq_f32(vabsx, vmagic_number);
    vrndmask = vorrq_u32(vrndmask, vmovq_n_u32(UINT32_C(0x80000000)));
    float32x4_t vrndabsx_pre = vrndabsx;
    vrndabsx = vsubq_f32(vrndabsx, vmagic_number);
    const float32x4_t vy = vbslq_f32(vrndmask, vx, vrndabsx);
     proof_neon_lane(vx.lane[0],i_base[off+0],vabsx.lane[0],vmagic_number.lane[0],vrndmask.lane[0],vrndabsx_pre.lane[0],vrndabsx.lane[0],vy.lane[0]);
        proof_neon_lane(vx.lane[1],i_base[off+1],vabsx.lane[1],vmagic_number.lane[1],vrndmask.lane[1],vrndabsx_pre.lane[1],vrndabsx.lane[1],vy.lane[1]);
        proof_neon_lane(vx.lane[2],i_base[off+2],vabsx.lane[2],vmagic_number.lane[2],vrndmask.lane[2],vrndabsx_pre.lane[2],vrndabsx.lane[2],vy.lane[2]);
        proof_neon_lane(vx.lane[3],i_base[off+3],vabsx.lane[3],vmagic_number.lane[3],vrndmask.lane[3],vrndabsx_pre.lane[3],vrndabsx.lane[3],vy.lane[3]); 

     
     
     
     
     
    float32x2_t vy_lo = vget_low_f32(vy);
    proof_vget2_join(i_base, vy_lo, vy, off, 0);
    if (batch & (2 * sizeof(float))) {
       
       
       
       
       
       
      proof_round_tail_separation(i_base,o_base,total,off);
       
       
       
       
       
       
       
       
       RoundTailFrame: ; 
      vst1_f32(output, vy_lo); output += 2;
      proof_store2_join(i_base, o_base, vy_lo, off);
      proof_output_range2(i_base, o_base, off);
      off = off + 2;
      vy_lo = vget_high_f32(vy);
       
       
       
       
       
       
       
       
       
       
       
       
      proof_vget2_join(i_base, vy_lo, vy, off, 2);
    }
    if (batch & (1 * sizeof(float))) {
      vst1_lane_f32(output, vy_lo, 0);
      proof_store1_join(i_base, o_base, vy_lo, off);
      proof_output_range1(i_base, o_base, off);
    }
  }
   switch (batch) {
    case 0: break;
    case 4:   break;
    case 8:   break;
    case 12:   break;
  } 
   
}
