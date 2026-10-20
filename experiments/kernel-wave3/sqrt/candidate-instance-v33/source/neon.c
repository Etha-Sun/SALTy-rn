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
  //@ ghost const float *i_base=input;
  //@ ghost float *o_base=output;
  //@ ghost size_t total=batch/sizeof(float);
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  /*@ loop invariant 0<=batch<=4*total && batch%4==0;
      loop invariant input==i_base+(total-batch/4);
      loop invariant output==o_base+(total-batch/4);
      loop invariant \valid(output+(0..batch/4-1));
      loop invariant \forall integer j; 0<=j<total-batch/4 ==> same_value(o_base[j],fp_sqrt32(i_base[j]));
      loop assigns batch,input,output,o_base[0..total-1]; loop variant batch; */
  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {
    float32x4_t vx = vld1q_f32(input); input += 4;
    float32x4_t vy = vsqrtq_f32(vx);
    //@ ghost proof_sqrt4_input(input-4,vx,vy);
    /*@ assert sqrt_neon4_values: \forall integer j; 0<=j<4 ==> same_value(vy.lane[j],fp_sqrt32(i_base[(total-batch/4)+j])); */
//@ ghost Unary4: ;
    vst1q_f32(output, vy);/*@ ghost
    /@ loop invariant 0<=k<=(total-batch/4)+(4);
       loop invariant \forall integer j; 0<=j<k ==> same_value(o_base[j],fp_sqrt32(i_base[j]));
       loop assigns k; loop variant (total-batch/4)+(4)-k; @/
    for(size_t k=0;k<(total-batch/4)+(4);k++) {
      /@ assert \valid_read(i_base+k); @/
      /@ assert \separated(i_base+k,o_base+((total-batch/4)..(total-batch/4)+(4)-1)); @/
      /@ assert same_float(i_base[k],\at(i_base[\at(k,Here)],Unary4)); @/
      if(k<(total-batch/4)) {
        /@ assert \valid_read(o_base+k); @/
        /@ assert \separated(o_base+k,o_base+((total-batch/4)..(total-batch/4)+(4)-1)); @/
        /@ assert same_float(o_base[k],\at(o_base[\at(k,Here)],Unary4)); @/
      } else {
        /@ assert 0<=k-(total-batch/4)<(4); @/
        /@ assert same_float(o_base[k],vy.lane[k-(total-batch/4)]); @/
      }
      /@ assert same_value(o_base[k],fp_sqrt32(i_base[k])); @/
    }
    */ output += 4;
  }
  //@ assert batch==0 || batch==4 || batch==8 || batch==12;
  //@ ghost proof_f32_tail_bits(batch);
  if (batch != 0) {
    float32x4_t vx = vld1q_f32(input);
    float32x4_t vy = vsqrtq_f32(vx);
    float32x2_t vy_lo = vget_low_f32(vy);
    if (batch & (2 * sizeof(float))) {
      //@ ghost proof_sqrt2_input(input,vx,vy,vy_lo);
      /*@ assert sqrt_neon2_values: \forall integer j; 0<=j<2 ==> same_value(vy_lo.lane[j],fp_sqrt32(i_base[(total-batch/4)+j])); */
//@ ghost Unary2: ;
    vst1_f32(output, vy_lo);/*@ ghost
    /@ loop invariant 0<=k<=(total-batch/4)+(2);
       loop invariant \forall integer j; 0<=j<k ==> same_value(o_base[j],fp_sqrt32(i_base[j]));
       loop assigns k; loop variant (total-batch/4)+(2)-k; @/
    for(size_t k=0;k<(total-batch/4)+(2);k++) {
      /@ assert \valid_read(i_base+k); @/
      /@ assert \separated(i_base+k,o_base+((total-batch/4)..(total-batch/4)+(2)-1)); @/
      /@ assert same_float(i_base[k],\at(i_base[\at(k,Here)],Unary2)); @/
      if(k<(total-batch/4)) {
        /@ assert \valid_read(o_base+k); @/
        /@ assert \separated(o_base+k,o_base+((total-batch/4)..(total-batch/4)+(2)-1)); @/
        /@ assert same_float(o_base[k],\at(o_base[\at(k,Here)],Unary2)); @/
      } else {
        /@ assert 0<=k-(total-batch/4)<(2); @/
        /@ assert same_float(o_base[k],vy_lo.lane[k-(total-batch/4)]); @/
      }
      /@ assert same_value(o_base[k],fp_sqrt32(i_base[k])); @/
    }
    */ output += 2;
      vy_lo = vget_high_f32(vy);
    }
    /*@ assert \forall integer j; 0<=j<total-(batch%8)/4 ==> same_value(o_base[j],fp_sqrt32(i_base[j])); */
    if (batch & (1 * sizeof(float))) {
      //@ assert output==o_base+(total-1);
      /*@ assert ((batch & 8) == 0) ==> (total-batch/4 == total-1); */
      /*@ assert ((batch & 8) != 0) ==> (total-batch/4 == total-3); */
      /*@ assert ((batch & 8) == 0) ==> same_float(vy_lo.lane[0], vy.lane[0]); */
      /*@ assert ((batch & 8) != 0) ==> same_float(vy_lo.lane[0], vy.lane[2]); */
      /*@ ghost
      if ((batch & 8) == 0)
        proof_sqrt_point(vx.lane[0],input[0],vy.lane[0]);
      else
        proof_sqrt_point(vx.lane[2],input[2],vy.lane[2]);
      */
      /*@ assert sqrt_tail0_value: ((batch & 8) == 0) ==> same_value(vy.lane[0], fp_sqrt32(i_base[total-1])); */
      /*@ assert sqrt_tail2_value: ((batch & 8) != 0) ==> same_value(vy.lane[2], fp_sqrt32(i_base[total-1])); */
      /*@ assert ((batch & 8) == 0) ==> same_value(vy_lo.lane[0], fp_sqrt32(i_base[total-1])); */
      /*@ assert ((batch & 8) != 0) ==> same_value(vy_lo.lane[0], fp_sqrt32(i_base[total-1])); */
      /*@ assert \forall integer j; 0<=j<1 ==> same_value(vy_lo.lane[j],fp_sqrt32(i_base[(total-1)+j])); */
//@ ghost Unary1: ;
    vst1_lane_f32(output, vy_lo, 0);/*@ ghost
    /@ loop invariant 0<=k<=(total-1)+(1);
       loop invariant sqrt_last_prefix: \forall integer j; 0<=j<k ==> same_value(o_base[j],fp_sqrt32(i_base[j]));
       loop assigns k; loop variant (total-1)+(1)-k; @/
    for(size_t k=0;k<(total-1)+(1);k++) {
      /@ assert \valid_read(i_base+k); @/
      /@ assert \separated(i_base+k,o_base+((total-1)..(total-1)+(1)-1)); @/
      /@ assert same_float(i_base[k],\at(i_base[\at(k,Here)],Unary1)); @/
      if(k<(total-1)) {
        /@ assert \valid_read(o_base+k); @/
        /@ assert \separated(o_base+k,o_base+((total-1)..(total-1)+(1)-1)); @/
        /@ assert same_float(o_base[k],\at(o_base[\at(k,Here)],Unary1)); @/
        /@ assert sqrt_last_old_point: same_value(\at(o_base[\at(k,Here)],Unary1),fp_sqrt32(\at(i_base[\at(k,Here)],Unary1))); @/
        /@ assert sqrt_last_old_transport: same_value(o_base[k],fp_sqrt32(\at(i_base[\at(k,Here)],Unary1))); @/
      } else {
        /@ assert 0<=k-(total-1)<(1); @/
        /@ assert integration_last_index: k==total-1; @/
        /@ assert sqrt_last_lane: same_value(vy_lo.lane[0],fp_sqrt32(i_base[total-1])); @/
        /@ assert sqrt_last_store: same_float(o_base[k],vy_lo.lane[k-(total-1)]); @/
      }
      /@ assert sqrt_last_value: same_value(o_base[k],fp_sqrt32(i_base[k])); @/
      proof_sqrt_prefix_extend(i_base,o_base,k);
    }
    */
    }
  }
  /*@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],fp_sqrt32(i_base[j])); */
}

/*@ \wp::strategy SqrtPrefixPointSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy SqrtPrefixPoint:
      \tactic("Wp.instance",\ingoal(P_same_value(repr_decode32(read_uint32(M,shift_float32(P,I))),fp_sqrt32(repr_decode32(read_uint32(M,shift_float32(Q,I)))))),
        \incontext(H:(\forall integer J; (0<=J && J<=K) ==> P_same_value(repr_decode32(read_uint32(M,shift_float32(P,J))),fp_sqrt32(repr_decode32(read_uint32(M,shift_float32(Q,J))))))),
        \select(H),\param("P1",I),\children(SqrtPrefixPointSMT)),
      \tactic("Wp.instance",\ingoal(P_same_value(repr_decode32(read_uint32(M,shift_float32(P,I))),sqrt_f32(repr_decode32(read_uint32(M,shift_float32(Q,I)))))),
        \incontext(H:(\forall integer J; (0<=J && J<=K) ==> P_same_value(repr_decode32(read_uint32(M,shift_float32(P,J))),sqrt_f32(repr_decode32(read_uint32(M,shift_float32(Q,J))))))),
        \select(H),\param("P1",I),\children(SqrtPrefixPointSMT)),
      \tactic("Wp.instance",\ingoal(P_same_value(from_repr32(read_uint32(M,shift_float32(P,I))),fp_sqrt32(from_repr32(read_uint32(M,shift_float32(Q,I)))))),
        \incontext(H:(\forall integer J; (0<=J && J<=K) ==> P_same_value(from_repr32(read_uint32(M,shift_float32(P,J))),fp_sqrt32(from_repr32(read_uint32(M,shift_float32(Q,J))))))),
        \select(H),\param("P1",I),\children(SqrtPrefixPointSMT)),
      \tactic("Wp.instance",\ingoal(P_same_value(from_repr32(read_uint32(M,shift_float32(P,I))),sqrt_f32(from_repr32(read_uint32(M,shift_float32(Q,I)))))),
        \incontext(H:(\forall integer J; (0<=J && J<=K) ==> P_same_value(from_repr32(read_uint32(M,shift_float32(P,J))),sqrt_f32(from_repr32(read_uint32(M,shift_float32(Q,J))))))),
        \select(H),\param("P1",I),\children(SqrtPrefixPointSMT)),SqrtPrefixPointSMT;
    \wp::proof SqrtPrefixPoint: sqrt_last_prefix;
*/
