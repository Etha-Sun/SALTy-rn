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
 pose proof(neon_store_slice k_2 0 4 (Z.quot batch_pre 4) X Y R R_2 R_3
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
 PreH16 HLA HLB PreH2) as HC.
 rewrite Z.add_0_r,store_all_slice in HC.
 pose proof (add_related_append k_2 4 X Y L_2 _ ltac:(lia) ltac:(lia) PreH17 HC) as HREL.
 fsep_apply (all_to_input input_a_pre (Z.quot batch_pre 4+3) X).
 fsep_apply (all_to_input input_b_pre (Z.quot batch_pre 4+3) Y).
 replace output with(output_pre+k_2*4)by lia.
 fsep_apply (join_rel_block output_pre k_2 4 X Y L_2 (n_vst1q_f32 R_3) ltac:(lia) ltac:(lia) PreH17 HC).
 Exists (L_2 ++ n_vst1q_f32 R_3) (k_2+4). entailer!.
 - replace(Z.quot(batch-4*4)4)with(Z.quot batch 4-4)by(symmetry;exact Hq). apply derivable1_refl.
 - change(k_2+4=Z.quot batch_pre 4-Z.quot(batch-16)4). rewrite Hq;lia.
Qed.
