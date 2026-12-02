Proof.
  unfold test_rvv_partial_solve_wit_11. intro Hpure. unfold test_rvv_partial_solve_wit_11_aux. pre_process.
  unfold UndefStructPredvfloat32m8_t.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (E : a_ptr-input_a_pre = k*4) by lia.
  rewrite E. rewrite Z.rem_mul, Z.quot_mul by lia.
  rewrite local_field_address. entailer!.
Qed.
