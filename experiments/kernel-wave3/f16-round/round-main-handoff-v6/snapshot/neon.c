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
  //@ ghost const float *i_base=input;
  //@ ghost float *o_base=output;
  //@ ghost size_t total=batch/sizeof(float);
  //@ ghost float32x4_t vrndabsx_pre4;
#line 13 "./neon.c"
  assert(batch != 0);
#line 14 "./neon.c"
  assert(batch % sizeof(float) == 0);
#line 15 "./neon.c"
  assert(input != NULL);
#line 16 "./neon.c"
  assert(output != NULL);

  const float32x4_t vmagic_number = vreinterpretq_f32_u32(vmovq_n_u32(UINT32_C(0x4B000000)));
  /*@ assert \forall integer j; 0<=j<4 ==> same_float(vmagic_number.lane[j],from_repr32(1258291200)); */
  /*@ loop invariant 0<=batch<=4*total && batch%4==0;
      loop invariant round_neon_input_allocation: \valid_read(i_base+(0..total+2));
      loop invariant round_neon_output_allocation: \valid(o_base+(0..total-1));
      loop invariant round_neon_separation: \separated(o_base+(0..total-1),i_base+(0..total+2));
      loop invariant input==i_base+(total-batch/4);
      loop invariant output==o_base+(total-batch/4);
      loop invariant \forall integer j; 0<=j<total-batch/4 ==> same_value(o_base[j],unary_value(i_base[j]));
      loop assigns batch,input,output,vrndabsx_pre4,o_base[0..total-1]; loop variant batch; */
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    const float32x4_t vx0123 = vld1q_f32(input); input += 4;

    const float32x4_t vabsx0123 = vabsq_f32(vx0123);
    uint32x4_t vrndmask0123 = vcaltq_f32(vmagic_number, vx0123);

    float32x4_t vrndabsx0123 = vaddq_f32(vabsx0123, vmagic_number);

    vrndmask0123 = vorrq_u32(vrndmask0123, vmovq_n_u32(UINT32_C(0x80000000)));
    //@ ghost vrndabsx_pre4 = vrndabsx0123;

    vrndabsx0123 = vsubq_f32(vrndabsx0123, vmagic_number);

    const float32x4_t vy0123 = vbslq_f32(vrndmask0123, vx0123, vrndabsx0123);
    /*@ ghost proof_neon_lane(vx0123.lane[0],i_base[total-batch/4+0],vabsx0123.lane[0],vmagic_number.lane[0],vrndmask0123.lane[0],vrndabsx_pre4.lane[0],vrndabsx0123.lane[0],vy0123.lane[0]);
        proof_neon_lane(vx0123.lane[1],i_base[total-batch/4+1],vabsx0123.lane[1],vmagic_number.lane[1],vrndmask0123.lane[1],vrndabsx_pre4.lane[1],vrndabsx0123.lane[1],vy0123.lane[1]);
        proof_neon_lane(vx0123.lane[2],i_base[total-batch/4+2],vabsx0123.lane[2],vmagic_number.lane[2],vrndmask0123.lane[2],vrndabsx_pre4.lane[2],vrndabsx0123.lane[2],vy0123.lane[2]);
        proof_neon_lane(vx0123.lane[3],i_base[total-batch/4+3],vabsx0123.lane[3],vmagic_number.lane[3],vrndmask0123.lane[3],vrndabsx_pre4.lane[3],vrndabsx0123.lane[3],vy0123.lane[3]); */

    vst1q_f32(output, vy0123); output += 4;
    //@ ghost proof_store4_join(i_base, o_base, vy0123, total-batch/4);
    //@ ghost proof_output_range4(i_base, o_base, total-batch/4);
  }
  //@ assert batch==0 || batch==4 || batch==8 || batch==12;
  //@ ghost proof_f32_tail_bits(batch);
  if XNN_UNLIKELY(batch != 0) {
    //@ ghost size_t off = total-batch/4;
    /*@ assert round_tail_total_bound: total<=SIZE_MAX/4-3; */
    /*@ assert round_tail_off_range: 0<=off<total; */
    /*@ assert round_tail_source: input==i_base+off; */
    /*@ assert round_tail_index_1: (size_t)(off+1)==off+1; */
    /*@ assert round_tail_index_2: (size_t)(off+2)==off+2; */
    /*@ assert round_tail_index_3: (size_t)(off+3)==off+3; */
    const float32x4_t vx = vld1q_f32(input);
    const float32x4_t vabsx = vabsq_f32(vx);
    uint32x4_t vrndmask = vcaltq_f32(vmagic_number, vx);
    float32x4_t vrndabsx = vaddq_f32(vabsx, vmagic_number);
    vrndmask = vorrq_u32(vrndmask, vmovq_n_u32(UINT32_C(0x80000000)));
    //@ ghost float32x4_t vrndabsx_pre = vrndabsx;
    vrndabsx = vsubq_f32(vrndabsx, vmagic_number);
    const float32x4_t vy = vbslq_f32(vrndmask, vx, vrndabsx);
    /*@ ghost proof_neon_lane(vx.lane[0],i_base[off+0],vabsx.lane[0],vmagic_number.lane[0],vrndmask.lane[0],vrndabsx_pre.lane[0],vrndabsx.lane[0],vy.lane[0]);
        proof_neon_lane(vx.lane[1],i_base[off+1],vabsx.lane[1],vmagic_number.lane[1],vrndmask.lane[1],vrndabsx_pre.lane[1],vrndabsx.lane[1],vy.lane[1]);
        proof_neon_lane(vx.lane[2],i_base[off+2],vabsx.lane[2],vmagic_number.lane[2],vrndmask.lane[2],vrndabsx_pre.lane[2],vrndabsx.lane[2],vy.lane[2]);
        proof_neon_lane(vx.lane[3],i_base[off+3],vabsx.lane[3],vmagic_number.lane[3],vrndmask.lane[3],vrndabsx_pre.lane[3],vrndabsx.lane[3],vy.lane[3]); */

    /*@ assert round_tail_value_0: same_value(vy.lane[0],unary_value(i_base[off])); */
    /*@ assert round_tail_value_1: same_value(vy.lane[1],unary_value(i_base[off+1])); */
    /*@ assert round_tail_value_2: same_value(vy.lane[2],unary_value(i_base[off+2])); */
    /*@ assert round_tail_value_3: same_value(vy.lane[3],unary_value(i_base[off+3])); */
    /*@ assert round_tail_values: \forall integer j; 0<=j<4 ==> same_value(vy.lane[j],unary_value(i_base[off+j])); */
    float32x2_t vy_lo = vget_low_f32(vy);
    //@ ghost proof_vget2_join(i_base, vy_lo, vy, off, 0);
    if (batch & (2 * sizeof(float))) {
      /*@ assert round_two_store_bound: off+2<=total; */
      /*@ assert round_two_output_pointer: output==o_base+off; */
      /*@ assert round_two_input_pointer_2: input+2==i_base+(off+2); */
      /*@ assert round_two_input_pointer_3: input+3==i_base+(off+3); */
      /*@ assert round_two_input_upper_2: off+2<=total+2; */
      /*@ assert round_two_input_upper_3: off+3<=total+2; */
      //@ ghost proof_round_tail_separation(i_base,o_base,total,off);
      /*@ assert round_frame_source_pre_2: same_float(input[2],vx.lane[2]); */
      /*@ assert round_frame_source_pre_3: same_float(input[3],vx.lane[3]); */
      /*@ assert round_frame_valid_2: \valid_read(input+2); */
      /*@ assert round_frame_separated_2: \separated(input+2,output+(0..1)); */
      /*@ assert round_frame_footprint_2: \valid_read(input+2) && \separated(input+2,output+(0..1)); */
      /*@ assert round_frame_valid_3: \valid_read(input+3); */
      /*@ assert round_frame_separated_3: \separated(input+3,output+(0..1)); */
      /*@ assert round_frame_footprint_3: \valid_read(input+3) && \separated(input+3,output+(0..1)); */
      /*@ ghost RoundTailFrame: ; */
      vst1_f32(output, vy_lo); output += 2;
      //@ ghost proof_store2_join(i_base, o_base, vy_lo, off);
      //@ ghost proof_output_range2(i_base, o_base, off);
      //@ ghost off = off + 2;
      vy_lo = vget_high_f32(vy);
      /*@ assert round_high_source_pointer: input+2==i_base+off; */
      /*@ assert round_frame_read_2: same_float(input[2],\at(input[2],RoundTailFrame)); */
      /*@ assert round_frame_read_3: same_float(input[3],\at(input[3],RoundTailFrame)); */
      /*@ assert round_high_index_1: (size_t)(off+1)==off+1; */
      /*@ assert round_high_map_0: same_float(vy_lo.lane[0],vy.lane[2]); */
      /*@ assert round_high_map_1: same_float(vy_lo.lane[1],vy.lane[3]); */
      /*@ assert round_high_map: \forall integer j; 0<=j<2 ==> same_float(vy_lo.lane[j],vy.lane[j+2]); */
      /*@ assert round_high_source_0: same_float(i_base[off],vx.lane[2]); */
      /*@ assert round_high_source_1: same_float(i_base[off+1],vx.lane[3]); */
      /*@ assert round_high_value_0: same_value(vy.lane[2],unary_value(i_base[off])); */
      /*@ assert round_high_value_1: same_value(vy.lane[3],unary_value(i_base[off+1])); */
      /*@ assert round_high_values: \forall integer j; 0<=j<2 ==> same_value(vy.lane[j+2],unary_value(i_base[off+j])); */
      //@ ghost proof_vget2_join(i_base, vy_lo, vy, off, 2);
    }
    if (batch & (1 * sizeof(float))) {
      vst1_lane_f32(output, vy_lo, 0);
      //@ ghost proof_store1_join(i_base, o_base, vy_lo, off);
      //@ ghost proof_output_range1(i_base, o_base, off);
    }
  }
  /*@ ghost switch (batch) {
    case 0: break;
    case 4: /@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],unary_value(i_base[j])); @/ break;
    case 8: /@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],unary_value(i_base[j])); @/ break;
    case 12: /@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],unary_value(i_base[j])); @/ break;
  } */
  /*@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],unary_value(i_base[j])); */
}
