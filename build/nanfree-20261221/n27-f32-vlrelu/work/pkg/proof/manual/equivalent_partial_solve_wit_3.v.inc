Proof.
  unfold equivalent_partial_solve_wit_3; intro Hpure; unfold equivalent_partial_solve_wit_3_aux; pre_process.
  assert (HS : Zlength (sublist 0 (batch_pre ÷ 4) X) = batch_pre ÷ 4) by (rewrite Zlength_sublist; lia).
  pose proof PreH2 as HP2; destruct HP2 as [HL _].
  assert (HV : Zlength (lrelu_values c (sublist 0 (batch_pre ÷ 4) X)) = batch_pre ÷ 4)
    by (rewrite lrelu_values_length, HS; reflexivity).
  entailer!.
Qed.
