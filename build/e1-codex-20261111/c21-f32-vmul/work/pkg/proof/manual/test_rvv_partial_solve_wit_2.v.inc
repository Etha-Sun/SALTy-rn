Proof. unfold test_rvv_partial_solve_wit_2; intro Hpure; unfold test_rvv_partial_solve_wit_2_aux; pre_process;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 try unfold UndefStructPredvfloat32m8_t;csimpl;entailer!;try lia;
 try(pose proof(Z.quot_rem batch 4 ltac:(lia));lia);
 try(pose proof(Z.quot_rem batch_pre 4 ltac:(lia));lia).
 Qed.
