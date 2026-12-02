Proof. unfold test_rvv_partial_solve_wit_8;intro Hpure;unfold test_rvv_partial_solve_wit_8_aux;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 replace(input_pre+i*4-input_pre)with(i*4)by lia.
 rewrite ?Z.rem_mul,?Z.quot_mul,?Z.rem_0_l,?Z.quot_0_l by lia.
 unfold UndefStructPredvfloat32m8_t;csimpl;entailer!;lia.
Qed.
