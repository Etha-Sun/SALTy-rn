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
 match goal with H:add_len_ok _ X Y |- _ => pose proof H as HOK end.
 pose proof HOK as Hshape; destruct Hshape as [HX HY].
 match goal with H:add_related k X Y L_2 |- _ => pose proof H as HREL end.
 match goal with H:n_vaddq_f32_rel R R_2 R_3 |- _ => pose proof H as HADD end.
 pose proof(neon_store_slice k 0 2 (Z.quot batch_pre 4) X Y R R_2 R_3
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HOK HLA HLB HADD) as HC2.
 rewrite Z.add_0_r, <-store_low_slice in HC2.
 fsep_apply(join_rel_block output_pre k 2 X Y L_2 _ ltac:(lia) ltac:(lia) HREL HC2).
 pose proof (add_related_append k 2 X Y L_2 _ ltac:(lia) ltac:(lia) HREL HC2) as HREL2.
 pose proof(neon_store_slice k 2 1 (Z.quot batch_pre 4) X Y R R_2 R_3
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HOK HLA HLB HADD) as HC1.
 rewrite <-store_lane_high_slice in HC1.
 replace(output_pre+k*4+2*4)with(output_pre+(k+2)*4)by lia.
 fsep_apply(join_rel_block output_pre (k+2) 1 X Y _ _ ltac:(lia) ltac:(lia) HREL2 HC1).
 pose proof (add_related_append (k+2) 1 X Y _ _ ltac:(lia) ltac:(lia) HREL2 HC1) as HREL3.
 replace(Z.quot batch_pre 4)with(((k+2)+1))by lia.
 Exists ((L_2 ++ n_vst1_f32 (n_vget_low_f32 R_3)) ++ n_vst1_lane_f32 (n_vget_high_f32 R_3) 0).
 try rewrite FloatArray.undef_full_empty. entailer!;lia.
Qed.
