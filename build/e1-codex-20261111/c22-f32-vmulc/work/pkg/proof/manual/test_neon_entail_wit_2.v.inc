Proof.
 unfold test_neon_entail_wit_2. right. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 replace (4*4) with 16 in * by reflexivity.
 destruct (aligned_step batch ltac:(lia) PreH9) as [Hq Hr].
 rewrite Hq, Hr. replace (Z.quot batch_pre 4-(Z.quot batch 4-4)) with (k_2+4) by lia.
 pose proof (Z.quot_rem batch 4 ltac:(lia)) as Qb.
 assert (Hrel : mul_related (k_2+4) X (Znth 0 B __default_fp32) (Y_2 ++ n_vst1q_f32 R_2)).
 { rewrite store4_slice. eapply append_neon with (R:=R); try eassumption; try lia.
   replace k_2 with (Z.quot batch_pre 4-Z.quot batch 4) by lia. assumption. }
 pose proof (merge_output output_pre k_2 4 Y_2 (n_vst1q_f32 R_2) ltac:(lia) ltac:(lia)) as Ho.
 replace (output_pre+k_2*4) with output in Ho by lia. sep_apply Ho.
 Exists (Y_2 ++ n_vst1q_f32 R_2). entailer!.
Qed.
