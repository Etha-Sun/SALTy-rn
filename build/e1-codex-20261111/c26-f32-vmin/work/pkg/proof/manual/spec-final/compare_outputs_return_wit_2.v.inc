Lemma proof_of_compare_outputs_return_wit_2 : compare_outputs_return_wit_2.
Proof.
  unfold compare_outputs_return_wit_2. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (HC : comparison_result n_pre X Y 0).
  { eapply comparison_result_bad with (i:=i) (d:=__default_fp32); try assumption; try lia.
    apply bad_observation; [assumption|auto]. }
  sep_apply (restore_read y_pre i n_pre Y __default_fp32 ltac:(lia)).
  sep_apply (restore_read x_pre i n_pre X __default_fp32 ltac:(lia)).
  all: entailer!; lia.
Qed.
