Proof.
 unfold test_rvv_partial_solve_wit_11; intro Hpure;unfold test_rvv_partial_solve_wit_11_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Hoff:input_b-input_b_pre=(Z.quot batch_pre 4-n)*4)by lia.
 rewrite Hoff. rewrite Z.rem_mul,Z.quot_mul by lia.
 entailer!;try lia;try(unfold UndefStructPredvfloat32m4_t;csimpl;entailer!).
Qed.
