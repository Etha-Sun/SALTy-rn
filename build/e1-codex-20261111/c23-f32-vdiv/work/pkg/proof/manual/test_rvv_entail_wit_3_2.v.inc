Proof.
 unfold test_rvv_entail_wit_3_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 rewrite Z.sub_diag,div_values_zero,FloatArray.full_empty.
 entailer!;try lia;try (apply Z.quot_pos;lia).
Qed.
