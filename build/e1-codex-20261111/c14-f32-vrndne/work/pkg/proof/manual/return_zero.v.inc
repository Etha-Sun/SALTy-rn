Proof.
  unfold test_rvv_return_wit_2. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (Hn : n = 0) by lia. subst n.
  assert (Hk : k = Z.quot batch_pre 4) by lia. subst k.
  rewrite ?Z.sub_0_r in *.
  assert (Hself : sublist 0 (Z.quot batch_pre 4) X = X).
  { apply sublist_self. lia. }
  assert (Hnil : sublist (Z.quot batch_pre 4) (Z.quot batch_pre 4) X = (@nil fp32)).
  { unfold sublist. apply sublist_nil. lia. }
  rewrite Hself, Hnil, FloatArray.full_empty, FloatArray.undef_full_empty.
  entailer!.
Qed.
