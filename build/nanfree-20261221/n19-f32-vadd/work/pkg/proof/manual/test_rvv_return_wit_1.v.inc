Proof.
 unfold test_rvv_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof(Z.quot_rem batch_pre 4 ltac:(lia)). entailer!;lia.
Qed.
