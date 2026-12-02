Proof.
 unfold test_neon_entail_wit_5. left. pre_process. c29_arith.
 prop_apply (CharArray.full_Zlength input_pre (batch_pre+7) L0). Intros.
 subst input output.
 replace (input_pre+k_2-input_pre) with k_2 by lia.
 fold (c29_d8 lo hi (win_get k_2 8 L0)).
 rewrite c29_d8_store by lia. unfold win_get.
 Exists (k_2+8).
 sep_apply (c29_merge_output output_pre lo hi k_2 8 (k_2+8) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 c29_abs_arrays. entailer!;lia.
Qed.
