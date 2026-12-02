Lemma proof_of_compare_outputs_partial_solve_wit_1 : compare_outputs_partial_solve_wit_1.
Proof.
  unfold compare_outputs_partial_solve_wit_1. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  sep_apply (expose_read x_pre i n_pre X __default_fp32 ltac:(lia)).
  all: entailer!; lia.
Qed.
