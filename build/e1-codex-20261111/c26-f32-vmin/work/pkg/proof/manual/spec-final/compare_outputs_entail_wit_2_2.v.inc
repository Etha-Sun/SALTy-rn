Lemma proof_of_compare_outputs_entail_wit_2_2 : compare_outputs_entail_wit_2_2.
Proof.
  unfold compare_outputs_entail_wit_2_2. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (HC : prefix_related (i+1) X Y).
  { eapply prefix_related_step with (n:=n_pre) (d:=__default_fp32); try assumption; try lia.
    apply comparator_observed. right; split; assumption. }
  sep_apply (restore_read y_pre i n_pre Y __default_fp32 ltac:(lia)).
  sep_apply (restore_read x_pre i n_pre X __default_fp32 ltac:(lia)).
  all: entailer!; lia.
Qed.
