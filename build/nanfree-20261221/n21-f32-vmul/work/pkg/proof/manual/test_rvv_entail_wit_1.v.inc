Proof.
 unfold test_rvv_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 Exists 0. rewrite mul_values_zero,FloatArray.full_empty.
 entailer!;try lia;apply Z.quot_pos;lia.
Qed.
