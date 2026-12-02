Proof.
 unfold test_neon_return_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Hb : batch=4).
 { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E | [E | [E | E]]];
   subst batch; cbn in *; congruence. }
 subst batch. change (Z.quot 4 4) with 1 in *.
 assert (HV : mul_related (k+1) X (Znth 0 B __default_fp32) (Y_2++(n_vst1_lane_f32 (n_vget_low_f32 R_2) 0))).
 { rewrite store1_slice. eapply append_neon with (R:=R);try eassumption;try lia.
   replace k with (Z.quot batch_pre 4-1) by lia. assumption. }
 sep_apply (mixed_to_input input_a_pre (Z.quot batch_pre 4) X ltac:(lia) ltac:(lia)).
 replace output with (output_pre+k*4) by lia.
 sep_apply (merge_output output_pre k 1 Y_2 (n_vst1_lane_f32 (n_vget_low_f32 R_2) 0) ltac:(lia) ltac:(lia)).
 replace (Z.quot batch_pre 4) with (k+1) by lia.
 Exists (Y_2++(n_vst1_lane_f32 (n_vget_low_f32 R_2) 0)).
 all: try rewrite FloatArray.undef_full_empty; entailer!;lia.
Qed.
