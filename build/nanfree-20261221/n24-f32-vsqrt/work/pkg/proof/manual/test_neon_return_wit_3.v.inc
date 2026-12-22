Proof.
 unfold test_neon_return_wit_3. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Hb : batch=8).
 { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E | [E | [E | E]]];
   subst batch; simpl Z.land in *; try congruence. }
 subst batch. change (Z.quot 8 4) with 2 in *.
 assert (HV : sqrt_related (k+2) X (Y_2++n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R)))).
 { rewrite store2_slice. eapply append_neon with (A:=R);try eassumption;try lia.
   replace k with (Z.quot batch_pre 4-2) by lia. assumption. }
 fsep_apply (all_to_input input_pre (Z.quot batch_pre 4+3) X).
 replace output with (output_pre+k*4) by lia.
 fsep_apply (merge_output output_pre k 2 Y_2 (n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R))) ltac:(lia) ltac:(lia)).
 replace (Z.quot batch_pre 4) with (k+2) by lia.
 Exists (Y_2++n_vst1_f32 (n_vget_low_f32 (n_vsqrtq_f32 R))).
 try rewrite FloatArray.undef_full_empty. entailer!;lia.
Qed.
