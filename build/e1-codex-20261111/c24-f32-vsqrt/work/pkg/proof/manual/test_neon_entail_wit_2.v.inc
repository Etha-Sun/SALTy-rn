Proof.
 unfold test_neon_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 match goal with H:sqrt_ok _ X |- _=>pose proof H as Hshape end; destruct Hshape as[HX Hok].
 pose proof (Z.quot_rem batch 4 ltac:(lia)) as Hqb.
 pose proof (Z.quot_rem batch_pre 4 ltac:(lia)) as Hqt.
 assert (Hq : Z.quot (batch-16) 4=Z.quot batch 4-4).
 { replace(batch-16)with(batch+(-4)*4)by ring. rewrite Z.quot_add by nia. lia. }
 assert (Hr : Z.rem (batch-16) 4=0).
 { replace(batch-16)with(batch+(-4)*4)by ring. rewrite Z.rem_add by nia. assumption. }
 assert(HLA:n_vld1q_f32_mix_rel k_2 (some_all X) R).
 { replace k_2 with(Z.quot batch_pre 4-Z.quot batch 4)by lia;assumption. }
 match goal with H:sqrt_ok _ X |- _=>pose proof H as HOK end.
 pose proof(neon_store_slice k_2 0 4 (Z.quot batch_pre 4) X R
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HOK HLA) as HC.
 rewrite Z.add_0_r,store_all_slice in HC.
 fsep_apply (all_to_input input_pre (Z.quot batch_pre 4+3) X).
 replace output with(output_pre+k_2*4)by lia.
 fsep_apply (join_sqrt_block output_pre k_2 4 X (n_vst1q_f32(n_vsqrtq_f32 R)) ltac:(lia) ltac:(lia) ltac:(lia) HC).
 Exists(k_2+4). entailer!.
 - replace(Z.quot(batch-4*4)4)with(Z.quot batch 4-4)by(symmetry;exact Hq). apply derivable1_refl.
 - change(k_2+4=Z.quot batch_pre 4-Z.quot(batch-16)4). rewrite Hq;lia.
Qed.
