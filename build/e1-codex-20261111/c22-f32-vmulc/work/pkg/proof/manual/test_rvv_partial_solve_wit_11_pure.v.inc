Proof.
  unfold test_rvv_partial_solve_wit_11_pure. left. pre_process.

  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (E : a_ptr-input_a_pre = k*4) by lia.
  rewrite E. rewrite Z.rem_mul, Z.quot_mul by lia.
  entailer!.
Qed.
