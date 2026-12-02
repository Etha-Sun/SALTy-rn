Lemma proof_of_test_rvv_partial_solve_wit_17 : test_rvv_partial_solve_wit_17.
Proof. unfold test_rvv_partial_solve_wit_17; intro Hpure; unfold test_rvv_partial_solve_wit_17_aux; pre_process; try unfold UndefStructPredvfloat32m4_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 csimpl; entailer!; rewrite ?Z.sub_diag, ?Z.quot_0_l, ?Z.rem_0_l in *;
 try lia; try (apply Z.quot_pos; lia);
 try (apply FloatArray.undef_full_split_to_undef_full; lia);
 try (apply quot_pos_multiple;lia); try (ptr_arith;lia);
 try apply UIntArray.full_to_undef_full.
 all: replace (n-i+vl) with vl by lia;apply derivable1_refl.
Qed.
