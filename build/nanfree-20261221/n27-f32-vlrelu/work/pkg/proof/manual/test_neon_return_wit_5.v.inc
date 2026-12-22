Proof.
  unfold test_neon_return_wit_5. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  subst batch. rewrite Z.quot_0_l, Z.sub_0_r in * by lia. subst k.
  assert (HXlen : Zlength X = batch_pre ÷ 4) by exact PreH9.
  sep_apply (mixed_to_input input_pre (batch_pre ÷ 4) X ltac:(lia) HXlen).
  Exists L_2. entailer!.
Qed.
