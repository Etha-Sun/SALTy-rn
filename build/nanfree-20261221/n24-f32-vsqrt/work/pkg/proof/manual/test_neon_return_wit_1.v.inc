Proof.
 unfold test_neon_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Hb : batch=12).
 { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E | [E | [E | E]]];
   subst batch; simpl Z.land in *; try congruence. }
 subst batch. change (Z.quot 12 4) with 3 in *.
 assert (HV : sqrt_related ((k+2)+1) X ((Y_2++n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R)))++n_vst1_lane_f32 (n_vget_high_f32 (n_vsqrtq_f32 R)) 0)).
 { rewrite <- app_assoc. rewrite store3_slice.
   replace ((k+2)+1) with (k+3) by lia.
   eapply append_neon with (A:=R);try eassumption;try lia.
   replace k with (Z.quot batch_pre 4-3) by lia. assumption. }
 fsep_apply (all_to_input input_pre (Z.quot batch_pre 4+3) X).
 replace output with (output_pre+k*4) by lia.
 fsep_apply (merge_output output_pre k 2 Y_2 (n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R))) ltac:(lia) ltac:(lia)).
 replace (output_pre+k*4+2*4) with (output_pre+(k+2)*4) by lia.
 fsep_apply (merge_output output_pre (k+2) 1 (Y_2++n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R))) (n_vst1_lane_f32 (n_vget_high_f32 (n_vsqrtq_f32 R)) 0) ltac:(lia) ltac:(lia)).
 replace (Z.quot batch_pre 4) with ((k+2)+1) by lia.
 Exists ((Y_2++n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R)))++n_vst1_lane_f32 (n_vget_high_f32 (n_vsqrtq_f32 R)) 0).
 try rewrite FloatArray.undef_full_empty. entailer!;lia.
Qed.
