Lemma proof_of_test_neon_return_wit_5 : test_neon_return_wit_5.
Proof.
 unfold test_neon_return_wit_5. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (batch=0) by lia. subst batch.
 replace (0 ÷ 4) with 0 in * by reflexivity.
 sep_apply (mixed_to_input input_a_pre (batch_pre ÷ 4) X ltac:(lia) ltac:(lia)).
 sep_apply (mixed_to_input input_b_pre (batch_pre ÷ 4) B ltac:(lia) ltac:(lia)).
 replace k with (batch_pre ÷ 4) by lia. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
