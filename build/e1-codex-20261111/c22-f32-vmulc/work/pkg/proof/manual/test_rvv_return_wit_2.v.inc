Proof.
  unfold test_rvv_return_wit_2. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (Hn : n = 0) by lia. subst n.
  assert (Hk : k = Z.quot batch_pre 4) by lia. subst k.
  rewrite ?Z.sub_0_r in *. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
