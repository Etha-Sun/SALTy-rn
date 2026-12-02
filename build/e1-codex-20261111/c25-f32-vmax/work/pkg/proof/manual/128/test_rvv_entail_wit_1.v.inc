Proof.
 unfold test_rvv_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply (FloatArray.full_Zlength input_a_pre (Z.quot batch_pre 4) X).
 prop_apply (FloatArray.full_Zlength input_b_pre (Z.quot batch_pre 4) B).
 Intros. Exists 0. cbn [max_values vgen Zseq].
 rewrite !FloatArray.full_empty. entailer!.
Qed.
