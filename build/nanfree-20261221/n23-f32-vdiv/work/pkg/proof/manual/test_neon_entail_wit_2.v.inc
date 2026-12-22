Proof.
 unfold test_neon_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 remember (n_vdivq_f32 R R_2) as R_3 eqn:HDIV in *.
 pose proof PreH15 as Hshape; destruct Hshape as [HX HY].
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
 assert(HL0:div_related (k_2+0) X Y L_2) by (rewrite Z.add_0_r;exact PreH16).
 pose proof(neon_store_piece k_2 0 4 X Y R R_2 R_3 L_2
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HLA HLB HDIV HL0) as HC.
 rewrite Z.add_0_r in HC. change (0+4) with 4 in HC. rewrite store_all_slice in HC.
 fsep_apply (all_to_input input_a_pre (Z.quot batch_pre 4+3) X).
 fsep_apply (all_to_input input_b_pre (Z.quot batch_pre 4+3) Y).
 replace output with(output_pre+k_2*4)by lia.
 fsep_apply (join_div_block output_pre k_2 4 L_2 (n_vst1q_f32 R_3) ltac:(lia) ltac:(lia)).
 Exists (L_2++n_vst1q_f32 R_3) (k_2+4). entailer!.
 - replace(Z.quot(batch-4*4)4)with(Z.quot batch 4-4)by(symmetry;exact Hq). apply derivable1_refl.
 - change(k_2+4=Z.quot batch_pre 4-Z.quot(batch-16)4). rewrite Hq;lia.
Qed.
