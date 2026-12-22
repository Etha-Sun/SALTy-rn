Proof.
  unfold test_neon_entail_wit_2. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  replace (4*4) with 16 in * by reflexivity.
  assert (Hb : batch = 4*(batch ÷ 4)).
  { pose proof (Z.quot_rem batch 4 ltac:(lia)). lia. }
  assert (Hnew : (batch-16) ÷ 4 = batch ÷ 4-4).
  { replace (batch-16) with ((batch ÷ 4-4)*4) by lia.
    rewrite Z.quot_mul by lia. reflexivity. }
  assert (HL : n_vld1q_f32_mix_rel k_2 (some_pre X 3) R).
  { rewrite PreH5. exact PreH3. }
  fold (neon_loaded_bits c R R_2).
  pose proof (neon_store_four (batch_pre ÷ 4) X k_2 c R R_2 L_2 ltac:(lia) ltac:(lia) PreH11 PreH12 HL PreH2) as Hrel.
  pose proof (merge_output output_pre k_2 4 L_2 (n_vst1q_f32 (neon_loaded_bits c R R_2)) ltac:(lia) ltac:(lia)) as Hm.
  replace (output_pre+k_2*4) with output in Hm by lia.
  sep_apply Hm.
  rewrite ?Hnew.
  replace (batch_pre ÷ 4 - (batch ÷ 4-4)) with (k_2+4) by lia.
  Exists (L_2 ++ n_vst1q_f32 (neon_loaded_bits c R R_2)).
  subst output.
  entailer!; try lia.
  replace (batch-16) with ((batch ÷ 4-4)*4) by lia.
  rewrite Z.rem_mul by lia. reflexivity.
Qed.
