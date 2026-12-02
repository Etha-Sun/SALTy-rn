Proof.
 unfold test_rvv_return_wit_1. left. pre_process.
 c29_arith.
 prop_apply (CharArray.full_Zlength input_pre (batch_pre+7) L0). Intros.
 assert (Hlast : k+vl = batch_pre) by lia.
 subst in_ptr out_ptr end_ptr.
 fold (c29_rvv_chunk lo hi vl (sublist k (batch_pre+7) L0) T T_2 T_3).
 rewrite c29_chunk by lia.
 replace (output_pre + k * 1) with (output_pre+k) by lia.
 sep_apply (c29_merge_output output_pre lo hi k vl (batch_pre+7) L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 rewrite Hlast.
 replace (batch_pre-k-vl) with 0 by lia.
 rewrite CharArray.undef_full_empty. entailer!.
Qed.
