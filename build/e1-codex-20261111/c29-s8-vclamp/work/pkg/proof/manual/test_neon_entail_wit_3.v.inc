Proof.
 unfold test_neon_entail_wit_3. left. pre_process. c29_arith.
 prop_apply (CharArray.full_Zlength input_pre (batch_pre+7) L0). Intros.
 subst input output.
 rewrite !c29_q16_raw by lia. unfold win_get.
 replace (input_pre+k_2-input_pre) with k_2 by lia.
 replace (input_pre+k_2+16-input_pre) with (k_2+16) by lia.
 replace (input_pre+k_2+(16+16)-input_pre) with (k_2+32) by lia.
 replace (input_pre+k_2+(16+16+16)-input_pre) with (k_2+48) by lia.
 Exists (k_2+64).
 sep_apply (c29_merge_output output_pre lo hi k_2 16 (k_2+16) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (output_pre+k_2+16) with (output_pre+(k_2+16)) by lia.
 sep_apply (c29_merge_output output_pre lo hi (k_2+16) 16 ((k_2+16)+16) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (k_2+16+16) with (k_2+32) by lia.
 replace (output_pre+k_2+(16+16)) with (output_pre+(k_2+32)) by lia.
 sep_apply (c29_merge_output output_pre lo hi (k_2+32) 16 ((k_2+32)+16) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (k_2+32+16) with (k_2+48) by lia.
 replace (output_pre+k_2+(16+16+16)) with (output_pre+(k_2+48)) by lia.
 sep_apply (c29_merge_output output_pre lo hi (k_2+48) 16 ((k_2+48)+16) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (k_2+48+16) with (k_2+64) by lia.
 c29_abs_arrays. entailer!; try lia; try (apply c29_char_undef_address;lia).
Qed.
