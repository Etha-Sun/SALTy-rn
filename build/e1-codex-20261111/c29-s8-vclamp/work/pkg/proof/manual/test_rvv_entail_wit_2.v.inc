Proof.
 unfold test_rvv_entail_wit_2. left. pre_process.
 c29_arith.
 prop_apply (CharArray.full_Zlength input_pre (batch_pre+7) L0). Intros.
 subst in_ptr out_ptr end_ptr.
 fold (c29_rvv_chunk lo hi vl (sublist k_2 (batch_pre+7) L0) T_2 T_4 T_5).
 rewrite c29_chunk by lia.
 replace (input_pre + k_2 + vl - input_pre) with (k_2+vl) by lia.
 Exists T_3 (k_2+vl).
 replace (output_pre + k_2 * 1) with (output_pre+k_2) by lia.
 sep_apply (c29_merge_output output_pre lo hi k_2 vl (batch_pre+7) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (batch_pre-k_2-vl) with (batch_pre-(k_2+vl)) by lia.
 entailer!; c29_arith.
Qed.
