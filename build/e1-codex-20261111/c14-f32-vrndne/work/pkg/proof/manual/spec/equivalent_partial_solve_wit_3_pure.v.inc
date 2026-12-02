Proof.
  unfold equivalent_partial_solve_wit_3_pure. left. pre_process.
  pose proof (proj1 PreH2) as HY.
  pose proof (rnd_values_length (Z.quot batch_pre 4) X PreH1) as HB.
  entailer!.
Qed.
