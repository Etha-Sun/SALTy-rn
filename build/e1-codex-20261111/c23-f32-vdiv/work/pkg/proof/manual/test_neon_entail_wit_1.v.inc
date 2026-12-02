Proof.
 unfold test_neon_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 Exists 0. rewrite div_values_zero, FloatArray.full_empty.
 entailer!;lia.
Qed.
