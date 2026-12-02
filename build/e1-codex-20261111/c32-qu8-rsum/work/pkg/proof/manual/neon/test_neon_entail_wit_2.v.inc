Proof. unfold test_neon_entail_wit_2; right; pre_process.
rewrite ?neon_zero16_sum, ?neon_zero16_length.
replace (batch_pre-batch+2048-2048) with (batch_pre-batch) by ring.
replace (2048-2048) with 0 by lia.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
entailer!; try lia; exact neon_zero16_bound.
Qed.
