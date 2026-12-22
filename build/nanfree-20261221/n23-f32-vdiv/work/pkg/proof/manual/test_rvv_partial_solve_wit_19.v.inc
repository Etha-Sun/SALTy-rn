Proof.
 unfold test_rvv_partial_solve_wit_19; intro Hpure; unfold test_rvv_partial_solve_wit_19_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size UndefStructPredvfloat32m4_t] in *.
 assert(HD:input_a-input_a_pre=(Z.quot batch_pre 4-n_2)*4)by lia.
 rewrite HD. rewrite ?Z.quot_mul, ?Z.rem_mul by lia.
 csimpl. entailer!;try lia.
 all: unfold UndefStructPredvfloat32m4_t;csimpl;entailer!.
Qed.
