Proof.
 unfold test_neon_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 remember (n_vdivq_f32 R R_2) as R_3 eqn:HDIV in *.
 destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
 subst batch; simpl Z.land in *; try congruence.
 all: try change (Z.quot 12 4) with 3 in *.
 all: try change (Z.quot 8 4) with 2 in *.
 all: try change (Z.quot 4 4) with 1 in *.
 match goal with H:div_len _ X Y |- _ => pose proof H as Hshape end.
 destruct Hshape as [HX HY].
 match goal with H:div_related _ X Y L_2 |- _ => pose proof H as HREL end.
 fsep_apply (all_to_input input_a_pre (Z.quot batch_pre 4+3) X).
 fsep_apply (all_to_input input_b_pre (Z.quot batch_pre 4+3) Y).
 replace output with(output_pre+k*4)by lia.
 assert(HLA:n_vld1q_f32_mix_rel k (some_all X) R).
 { replace k with(Z.quot batch_pre 4-3)by lia;assumption. }
 assert(HLB:n_vld1q_f32_mix_rel k (some_all Y) R_2).
 { replace k with(Z.quot batch_pre 4-3)by lia;assumption. }
 pose proof HDIV as HADD.
 assert(HL0:div_related (k+0) X Y L_2) by (rewrite Z.add_0_r;exact HREL).

 pose proof(neon_store_piece k 0 2 X Y R R_2 R_3 L_2
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HLA HLB HADD HL0) as HC2.
 rewrite Z.add_0_r in HC2. change (0+2) with 2 in HC2. rewrite <-store_low_slice in HC2.
 fsep_apply(join_div_block output_pre k 2 L_2 (n_vst1_f32(n_vget_low_f32 R_3)) ltac:(lia) ltac:(lia)).
 pose proof(neon_store_piece k 2 1 X Y R R_2 R_3 (L_2++n_vst1_f32(n_vget_low_f32 R_3))
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HLA HLB HADD HC2) as HC1.
 change (2+1) with 3 in HC1. rewrite <-store_lane_high_slice in HC1.
 replace(output_pre+k*4+2*4)with(output_pre+(k+2)*4)by lia.
 fsep_apply(join_div_block output_pre (k+2) 1 (L_2++n_vst1_f32(n_vget_low_f32 R_3)) (n_vst1_lane_f32(n_vget_high_f32 R_3) 0) ltac:(lia) ltac:(lia)).
 replace(Z.quot batch_pre 4)with(((k+2)+1))by lia.
 Exists ((L_2++n_vst1_f32(n_vget_low_f32 R_3))++n_vst1_lane_f32(n_vget_high_f32 R_3) 0).
 try rewrite FloatArray.undef_full_empty. entailer!;try lia.
Qed.
