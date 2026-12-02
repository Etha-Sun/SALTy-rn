Proof.
  unfold test_neon_entail_wit_1. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  prop_apply FloatArray.full_Zlength. Intros.
  sep_apply (input_to_mixed input_pre (Z.quot batch_pre 4) X ltac:(lia) ltac:(lia)).
  Exists (@nil fp32) 0. rewrite FloatArray.full_empty.
  entailer!; try lia. apply neon_values_nil.
Qed.
