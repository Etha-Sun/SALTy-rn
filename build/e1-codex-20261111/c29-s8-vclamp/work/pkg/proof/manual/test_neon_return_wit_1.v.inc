Proof.
 unfold test_neon_return_wit_1. left. pre_process. c29_arith.
 assert (Hbatch : batch = 7).
 { assert (batch=0 \/ batch=1 \/ batch=2 \/ batch=3 \/ batch=4 \/ batch=5 \/ batch=6 \/ batch=7) as E by lia.
    destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst batch; c29_eval_bits; lia. }
 subst batch.
 prop_apply (CharArray.full_Zlength input_pre (batch_pre+7) L0). Intros.
 subst input output.
 replace (input_pre+k-input_pre) with k by lia.
 fold (c29_d8 lo hi (win_get k 8 L0)).
 replace (output_pre+k+(4+2)) with (output_pre+k+6) by lia.
 rewrite ?c29_tail4, ?c29_tail2_after4, ?c29_tail2,
  ?c29_tail1_after6, ?c29_tail1_after4, ?c29_tail1_after2, ?c29_tail1 by lia.
 pose proof (c29_merge_slice output_pre lo hi k 0 4 L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HM.
 rewrite ?Z.add_0_r in HM. sep_apply HM. clear HM.
 replace (k+0+4) with (k+4) by lia.
 pose proof (c29_merge_slice output_pre lo hi k 4 2 L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HM.
 rewrite ?Z.add_0_r in HM. sep_apply HM. clear HM.
 replace (k+4+2) with (k+6) by lia.
 pose proof (c29_merge_slice output_pre lo hi k 6 1 L0
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HM.
 rewrite ?Z.add_0_r in HM. sep_apply HM. clear HM.
 replace (k+6+1) with (k+7) by lia.
 replace (k+7) with batch_pre by lia.
 try rewrite CharArray.undef_full_empty.
 c29_abs_arrays. entailer!;lia.
Qed.
