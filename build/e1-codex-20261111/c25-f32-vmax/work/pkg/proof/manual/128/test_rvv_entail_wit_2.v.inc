Proof.
 unfold test_rvv_entail_wit_2. right. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 subst input_a input_b output.
 replace (input_a_pre + k_2 * 4 - input_a_pre) with (k_2*4) by lia.
 replace (input_b_pre + k_2 * 4 - input_b_pre) with (k_2*4) by lia.
 rewrite !Z.quot_mul by lia.
 rewrite rvv_block_values by lia.
 replace (batch_pre ÷ 4 - n) with k_2 by lia.
 replace (batch_pre ÷ 4 - (n-32)) with (k_2+32) by lia.
 replace (sublist k_2 (batch_pre ÷ 4) X) with (sublist k_2 (Zlength X) X) by (rewrite PreH12; reflexivity).
 replace (sublist k_2 (batch_pre ÷ 4) B) with (sublist k_2 (Zlength B) B) by (rewrite PreH13; reflexivity).
 rewrite max_values_append by lia. entailer!.
Qed.
