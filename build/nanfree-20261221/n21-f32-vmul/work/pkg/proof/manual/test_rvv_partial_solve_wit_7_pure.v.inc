Proof. unfold test_rvv_partial_solve_wit_7_pure; left; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Hoffset:input_a-input_a_pre=k*4)by lia.
 rewrite Hoffset, Z.quot_mul, Z.rem_mul by lia.
 unfold UndefStructPredvfloat32m8_t;csimpl;entailer!;lia.
 Qed.
