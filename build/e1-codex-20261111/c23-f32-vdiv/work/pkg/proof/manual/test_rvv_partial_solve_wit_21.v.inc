Proof.
 unfold test_rvv_partial_solve_wit_21; intro Hpure; unfold test_rvv_partial_solve_wit_21_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size UndefStructPredvfloat32m4_t] in *.
 assert(HD:input_b-input_b_pre=(Z.quot batch_pre 4-n_2)*4)by lia.
 rewrite HD. rewrite ?Z.quot_mul, ?Z.rem_mul by lia.
 csimpl. entailer!;try lia.
 all: unfold UndefStructPredvfloat32m4_t;csimpl;entailer!.
Qed.
