Proof.
 unfold test_neon_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
 subst batch; simpl Z.land in *; try congruence.
 all: try change (Z.quot 12 4) with 3 in *.
 all: try change (Z.quot 8 4) with 2 in *.
 all: try change (Z.quot 4 4) with 1 in *.
 fsep_apply (all_to_input input_a_pre (Z.quot batch_pre 4+3) X).
 fsep_apply (all_to_input input_b_pre (Z.quot batch_pre 4+3) Y).
 replace output with(output_pre+k*4)by lia.
 assert(HLA:n_vld1q_f32_mix_rel k (some_all X) R).
 { replace k with(Z.quot batch_pre 4-3)by lia;assumption. }
 assert(HLB:n_vld1q_f32_mix_rel k (some_all Y) R_2).
 { replace k with(Z.quot batch_pre 4-3)by lia;assumption. }
 pose proof (eq_refl (n_vsubq_f32 R R_2)) as HADD.
 pose proof(neon_store_slice k 0 2 X Y R R_2 (n_vsubq_f32 R R_2)
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HLA HLB HADD) as HC2.
 rewrite Z.add_0_r, <-store_low_slice in HC2.
 fsep_apply(join_rel_block output_pre k 2 L_2 (n_vst1_f32 (n_vget_low_f32 (n_vsubq_f32 R R_2))) ltac:(lia) ltac:(lia)).
 pose proof(neon_store_slice k 2 1 X Y R R_2 (n_vsubq_f32 R R_2)
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HLA HLB HADD) as HC1.
 rewrite <-store_lane_high_slice in HC1.
 replace(output_pre+k*4+2*4)with(output_pre+(k+2)*4)by lia.
 fsep_apply(join_rel_block output_pre (k+2) 1 (L_2 ++ n_vst1_f32 (n_vget_low_f32 (n_vsubq_f32 R R_2))) (n_vst1_lane_f32 (n_vget_high_f32 (n_vsubq_f32 R R_2)) 0) ltac:(lia) ltac:(lia)).
 replace(Z.quot batch_pre 4)with(((k+2)+1))by lia.
 try rewrite FloatArray.undef_full_empty.
 Exists ((L_2 ++ n_vst1_f32 (n_vget_low_f32 (n_vsubq_f32 R R_2))) ++ n_vst1_lane_f32 (n_vget_high_f32 (n_vsubq_f32 R R_2)) 0).
 entailer!.
 apply (sub_related_app (k+2) 1);[lia|lia|apply sub_related_app;[lia|lia|assumption|exact HC2]|exact HC1].
Qed.
