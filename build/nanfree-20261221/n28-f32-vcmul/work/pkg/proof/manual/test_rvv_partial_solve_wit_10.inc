Proof.
 unfold test_rvv_partial_solve_wit_10. intro Hpure. unfold test_rvv_partial_solve_wit_10_aux. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof(Z.quot_rem batch_pre 4 ltac:(lia))as HB.
 pose proof(Z.quot_rem batch_pre 2 ltac:(lia))as HB2.
 pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia))as HR2.
 assert(Hq2:0<=Z.quot batch_pre 2)by(apply Z.quot_pos;lia).
 prop_apply(vcmul_full_index_valid input_b_pre (Z.quot batch_pre 2+3) Y (0) (of32 0) ltac:(lia)). Intros_p HP0.
 prop_apply(vcmul_full_index_valid input_b_pre (Z.quot batch_pre 2+3) Y (Z.quot batch_pre 4) (of32 0) ltac:(lia)). Intros_p HP1.
 assert(Ecast:unsigned_last_nbits(unsigned_last_nbits input_b_pre 64+batch_pre)64=input_b_pre+batch_pre)by(apply vcmul_uintptr_add;lia).
 rewrite Ecast.
 replace(input_b_pre+batch_pre-input_b_pre)with batch_pre by lia.
 try unfold UndefStructPredvfloat32m2_t.
 repeat rewrite local_field_address. csimpl. entailer!;try lia.
Qed.
