Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof.
 unfold test_neon_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply (FloatArray.full_Zlength input_a_pre (batch_pre ÷ 4) X).
 prop_apply (FloatArray.full_Zlength input_b_pre (batch_pre ÷ 4) B). Intros.
 sep_apply (input_to_mixed input_a_pre (batch_pre ÷ 4) X ltac:(lia) ltac:(lia)).
 sep_apply (input_to_mixed input_b_pre (batch_pre ÷ 4) B ltac:(lia) ltac:(lia)).
 Exists 0. cbn [neon_min_values vgen Zseq]. rewrite FloatArray.full_empty. entailer!.
Qed.
