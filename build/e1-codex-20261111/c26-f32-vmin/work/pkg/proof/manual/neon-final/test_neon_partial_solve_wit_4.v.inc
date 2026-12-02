Lemma proof_of_test_neon_partial_solve_wit_4 : test_neon_partial_solve_wit_4.
Proof. unfold test_neon_partial_solve_wit_4; intro Hpure; unfold test_neon_partial_solve_wit_4_aux; pre_process; try unfold UndefStructPredfloat32x4_t, UndefStructPredfloat32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 csimpl; entailer!; rewrite ?Z.sub_diag, ?Z.quot_0_l, ?Z.rem_0_l in *;
 try lia; try (apply Z.quot_pos; lia);
 try (apply FloatArray.undef_full_split_to_undef_full; lia);
 try (apply quot_pos_multiple;lia); try (ptr_arith;lia);
 try apply UIntArray.full_to_undef_full.
Qed.
