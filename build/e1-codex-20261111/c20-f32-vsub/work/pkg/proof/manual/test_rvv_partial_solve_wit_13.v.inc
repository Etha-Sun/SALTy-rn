Proof.
 unfold test_rvv_partial_solve_wit_13. intro Hpure. unfold test_rvv_partial_solve_wit_13_aux. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Hdiff: input_b-input_b_pre=(Z.quot batch_pre 4-n)*4)by lia.
 rewrite Hdiff, Z.quot_mul, Z.rem_mul by lia.
 try unfold UndefStructPredvfloat32m8_t; csimpl; entailer!;lia.
Qed.
