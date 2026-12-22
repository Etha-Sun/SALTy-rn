Proof.
 unfold test_neon_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof PreH16 as Hshape; destruct Hshape as [HX HY].
 pose proof (Z.quot_rem batch 4 ltac:(lia)) as Hqb.
 pose proof (Z.quot_rem batch_pre 4 ltac:(lia)) as Hqt.
 assert (Hq : Z.quot (batch-16) 4=Z.quot batch 4-4).
 { replace(batch-16)with(batch+(-4)*4)by ring. rewrite Z.quot_add by nia. lia. }
 assert (Hr : Z.rem (batch-16) 4=0).
 { replace(batch-16)with(batch+(-4)*4)by ring. rewrite Z.rem_add by nia. assumption. }
 assert(HLA:n_vld1q_f32_mix_rel k_2 (some_all X) R).
 { replace k_2 with(Z.quot batch_pre 4-Z.quot batch 4)by lia;assumption. }
 assert(HLB:n_vld1q_f32_mix_rel k_2 (some_all Y) R_2).
 { replace k_2 with(Z.quot batch_pre 4-Z.quot batch 4)by lia;assumption. }
 assert (Hrel : mul_related (k_2+4) X Y (O_2 ++ n_vst1q_f32 R_3)).
 { rewrite store4_slice. eapply append_neon with (A:=R) (B:=R_2) (R:=R_3);
   try eassumption; try lia. }
 fsep_apply (all_to_input input_a_pre (Z.quot batch_pre 4+3) X).
 fsep_apply (all_to_input input_b_pre (Z.quot batch_pre 4+3) Y).
 replace output with(output_pre+k_2*4)by lia.
 fsep_apply (merge_output output_pre k_2 4 O_2 (n_vst1q_f32 R_3) ltac:(lia) ltac:(lia)).
 Exists (O_2 ++ n_vst1q_f32 R_3) (k_2+4). entailer!.
 - replace(Z.quot(batch-4*4)4)with(Z.quot batch 4-4)by(symmetry;exact Hq). apply derivable1_refl.
 - change(k_2+4=Z.quot batch_pre 4-Z.quot(batch-16)4). rewrite Hq;lia.
Qed.
