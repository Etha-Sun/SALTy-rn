Lemma proof_of_compare_outputs_partial_solve_wit_2 : compare_outputs_partial_solve_wit_2.
Proof.
  unfold compare_outputs_partial_solve_wit_2. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  sep_apply (expose_read y_pre i n_pre Y __default_fp32 ltac:(lia)).
  all: entailer!; lia.
Qed.
