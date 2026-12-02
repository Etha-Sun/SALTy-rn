Lemma proof_of_compare_outputs_return_wit_1 : compare_outputs_return_wit_1.
Proof.
  unfold compare_outputs_return_wit_1. right. pre_process.
  assert (Hi : i=n_pre) by lia. subst i.
  assert (HC : comparison_result n_pre X Y 1).
  { left. split; [reflexivity|]. repeat split; assumption. }
  entailer!.
Qed.
