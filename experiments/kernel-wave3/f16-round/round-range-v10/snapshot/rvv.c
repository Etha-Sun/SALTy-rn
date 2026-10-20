void test_rvv(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params) XNN_OOB_READS
{
  //@ ghost const float *i_base=input;
  //@ ghost float *o_base=output;
  //@ ghost size_t total=batch/sizeof(float);
  //@ ghost vfloat32m8_t vrndabsx_pre;
  //@ ghost vfloat32m8_t vy_pre;
#line 7 "./rvv.c"
  assert(batch != 0);
#line 8 "./rvv.c"
  assert(batch % sizeof(float) == 0);
#line 9 "./rvv.c"
  assert(input != NULL);
#line 10 "./rvv.c"
  assert(output != NULL);

  size_t n = batch / sizeof(float);
  /*@ loop invariant 0<=n<=total;
      loop invariant integration_output_allocation: \valid(o_base+(0..total-1));
      loop invariant integration_input_allocation: \valid_read(i_base+(0..total+2));
      loop invariant input==i_base+(total-n);
      loop invariant output==o_base+(total-n);
      loop invariant \forall integer j; 0<=j<total-n ==> same_value(o_base[j],unary_value(i_base[j]));
      loop assigns n,input,output,vrndabsx_pre,vy_pre,o_base[0..total-1]; loop variant n; */
  while (n > 0) {
    size_t vl = __riscv_vsetvl_e32m8(n);
    /*@ assert integration_vl_exact: vl==(n<RVV_CAP?n:RVV_CAP); */
    /*@ assert integration_vl_positive: 0<vl && vl<=n && vl<=RVV_CAP; */
    /*@ assert round_offset_cast: (size_t)(total-n)==total-n; */
    vfloat32m8_t vx = __riscv_vle32_v_f32m8(input, vl);

    vfloat32m8_t vabsx = __riscv_vfabs_v_f32m8(vx, vl);
    
    // vcaltq_f32(vmagic_number, vx) -> abs(magic) < abs(vx)
    vbool4_t cmp = __riscv_vmfgt_vf_f32m8_b4(vabsx, 8388608.0f, vl);

    vfloat32m8_t vrndabsx = __riscv_vfadd_vf_f32m8(vabsx, 8388608.0f, vl);
    //@ ghost vrndabsx_pre = vrndabsx;
    vrndabsx = __riscv_vfsub_vf_f32m8(vrndabsx, 8388608.0f, vl);

    // Combine sign bit of vx with bits 0-30 of vrndabsx
    vfloat32m8_t vrnd_signed = __riscv_vfsgnj_vv_f32m8(vrndabsx, vx, vl);
    
    // Select vx if cmp is true, else vrnd_signed
    vfloat32m8_t vy = __riscv_vmerge_vvm_f32m8(vrnd_signed, vx, cmp, vl);

    // NaN fixup: NEON propagates the NaN payload and quiets it.
    // RVV arithmetic canonicalizes NaNs, so we manually restore the quieted original NaN.
    vbool4_t is_nan = __riscv_vmfne_vv_f32m8_b4(vx, vx, vl);
    vuint32m8_t vx_u32 = __riscv_vreinterpret_v_f32m8_u32m8(vx);
    vuint32m8_t vx_quiet = __riscv_vor_vx_u32m8(vx_u32, UINT32_C(0x00400000), vl);
    vfloat32m8_t vx_qnan = __riscv_vreinterpret_v_u32m8_f32m8(vx_quiet);
    //@ ghost vy_pre = vy;
    vy = __riscv_vmerge_vvm_f32m8(vy, vx_qnan, is_nan, vl);

    __riscv_vse32_v_f32m8(output, vy, vl);

    input += vl;
    /*@ ghost
      /@ loop invariant 0<=l<=vl;
          loop invariant \forall integer j; 0<=j<l ==> same_value(vy.lane[j],unary_value(i_base[total-n+j]));
          loop assigns l; loop variant vl-l; @/
      for(size_t l=0;l<vl;l++) {
        proof_rvv_lane(vx.lane[l],i_base[total-n+l],vabsx.lane[l],cmp.lane[l],vrndabsx_pre.lane[l],vrndabsx.lane[l],vrnd_signed.lane[l],vy_pre.lane[l],is_nan.lane[l],vx_u32.lane[l],vx_quiet.lane[l],vx_qnan.lane[l],vy.lane[l]);
      }
    */
    /*@ assert \forall integer j; 0<=j<vl ==> same_value(vy.lane[j],unary_value(i_base[total-n+j])); */
    //@ ghost proof_store_join(i_base, o_base, vy, total-n, vl);
    //@ ghost proof_output_range(i_base, o_base, total-n, vl);
    output += vl;
    n -= vl;
  }
  /*@ assert \forall integer j; 0<=j<total ==> same_value(o_base[j],unary_value(i_base[j])); */
}
/*@ \wp::strategy RoundRangeSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy RoundRangePoint:
      \tactic("Wp.instance",
        \ingoal(P_same_value(repr_decode32(read_uint32(M,shift_float32(P,I))),L_unary_value(repr_decode32(read_uint32(M,shift_float32(Q,I)))))),
        \incontext(H:(\forall integer J; _ ==> P_same_value(repr_decode32(read_uint32(M,shift_float32(P,J+OFF))),L_unary_value(repr_decode32(read_uint32(M,shift_float32(Q,J+OFF))))))),
        \select(H),\param("P1",I-OFF),\children(RoundRangeSMT)),RoundRangeSMT;
    \wp::proof RoundRangePoint: round_range_values;
*/

/*@ \wp::strategy RoundStoreSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy RoundStoreValue:
      \tactic("Wp.instance",
        \ingoal(P_same_value(repr_decode32(read_uint32(M,shift_float32(P,X))),L_unary_value(repr_decode32(read_uint32(M,shift_float32(Q,X)))))),
        \incontext(H:(\forall integer J; _ ==> P_same_value(A[J],L_unary_value(repr_decode32(read_uint32(M,shift_float32(Q,\any(J+OFF,OFF+J)))))))),
        \select(H),\param("P1",X-OFF),\children(RoundStoreSMT)),RoundStoreSMT;
    \wp::strategy RoundStoreBoth:
      \tactic("Wp.instance",
        \ingoal(P_same_value(repr_decode32(read_uint32(M,shift_float32(P,X))),L_unary_value(repr_decode32(read_uint32(M,shift_float32(Q,X)))))),
        \incontext(H:(\forall integer J; _ ==> P_same_float(repr_decode32(read_uint32(M,shift_float32(P,\any(J+OFF,OFF+J)))),A[J]))),
        \select(H),\param("P1",X-OFF),\children(RoundStoreValue)),RoundStoreValue;
    \wp::proof RoundStoreBoth: round_store_values;
*/

/*@ \wp::strategy RoundSourcePoint:
      \tactic("Wp.instance",
        \ingoal(P_same_value(A[I],L_unary_value(repr_decode32(read_uint32(M,shift_float32(P,I+to_uint64(OFF))))))),
        \incontext(H:(\forall integer J; _ ==> P_same_value(A[J],L_unary_value(repr_decode32(read_uint32(M,shift_float32(P,\any(J+OFF,OFF+J)))))))),
        \select(H),\param("P1",I),\children(RoundRangeSMT)),RoundRangeSMT;
    \wp::strategy RoundWrittenPoint:
      \tactic("Wp.instance",
        \ingoal(P_same_float(repr_decode32(read_uint32(M,shift_float32(P,I+to_uint64(OFF)))),A[I])),
        \incontext(H:(\forall integer J; _ ==> P_same_float(repr_decode32(read_uint32(M,shift_float32(P,\any(J+OFF,OFF+J)))),A[J]))),
        \select(H),\param("P1",I),\children(RoundRangeSMT)),RoundRangeSMT;
    \wp::proof RoundSourcePoint: round_store_source;
    \wp::proof RoundWrittenPoint: round_store_written;
    \wp::proof RoundRangeSMT: round_offset_cast;
*/
