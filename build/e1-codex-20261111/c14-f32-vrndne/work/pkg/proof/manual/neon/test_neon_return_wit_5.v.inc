Proof.
  unfold test_neon_return_wit_5. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  subst batch. change (Z.quot 0 4) with 0 in *. rewrite ?Z.sub_0_r in *.
  assert (Hk : k=Z.quot batch_pre 4) by lia. subst k.
  sep_apply (mixed_to_input input_pre (Z.quot batch_pre 4) X ltac:(lia) ltac:(lia)).
  Exists Y_2. entailer!. all: lia.
Qed.
