Proof.
  unfold equivalent_partial_solve_wit_3_pure. try left. pre_process.
  assert (HS : Zlength (sublist 0 (batch_pre ÷ 4) X) = batch_pre ÷ 4) by (rewrite Zlength_sublist; lia).
  pose proof PreH2 as HP2; destruct HP2 as [HL _].
  entailer!.
  rewrite lrelu_values_length, HS; reflexivity.
Qed.
