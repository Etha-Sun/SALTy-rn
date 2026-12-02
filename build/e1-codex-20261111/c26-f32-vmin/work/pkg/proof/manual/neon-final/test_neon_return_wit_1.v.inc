Lemma proof_of_test_neon_return_wit_1 : test_neon_return_wit_1.
Proof.
 unfold test_neon_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (E : batch=12).
 { assert (Hcases : batch=0 \/ batch=4 \/ batch=8 \/ batch=12) by (apply aligned_tail_cases; lia || assumption).
 destruct Hcases as [E|[E|[E|E]]]; subst batch; cbn in *; lia. }
 subst batch.
 replace (12 ÷ 4) with 3 in * by reflexivity.
 sep_apply (mixed_to_input input_a_pre (batch_pre ÷ 4) X ltac:(lia) ltac:(lia)).
 sep_apply (mixed_to_input input_b_pre (batch_pre ÷ 4) B ltac:(lia) ltac:(lia)).
 replace (batch_pre ÷ 4 - 3) with k in PreH4, PreH3 by lia.
 rewrite ?store_low_slice, ?store_lane_low_slice, ?store_lane_high_slice.
 subst output.
 pose proof (neon_extend output_pre k 0 2 X B R R_2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH4 PreH3) as Ho.
 replace (k+0) with k in Ho by lia.
 replace (0+2) with 2 in Ho by lia.
 sep_apply Ho. clear Ho.
 pose proof (neon_extend output_pre k 2 1 X B R R_2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH4 PreH3) as Ho.
 replace (k+0) with k in Ho by lia.
 replace (2+1) with 3 in Ho by lia.
 replace (output_pre+(k+2)*4) with (output_pre+k*4+2*4) in Ho by ring.
 sep_apply Ho. clear Ho.
 replace (k+2+1) with (batch_pre ÷ 4) by lia.
 rewrite FloatArray.undef_full_empty. entailer!.
Qed.
