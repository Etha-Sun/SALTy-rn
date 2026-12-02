Proof.
  unfold test_rvv_entail_wit_1. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  prop_apply (FloatArray.full_Zlength input_pre (Z.quot batch_pre 4) X).
  Intros.
  assert (Hself : sublist 0 (Z.quot batch_pre 4) X = X).
  { apply sublist_self. lia. }
  Exists 0.
  rewrite rnd_values_zero.
  replace (sublist 0 0 X) with (@nil fp32) by reflexivity.
  rewrite Hself, !FloatArray.full_empty.
  entailer!.
Qed.
