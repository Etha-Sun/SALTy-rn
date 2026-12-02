Proof.
  unfold equivalent_partial_solve_wit_3. intro Hpure.
  unfold equivalent_partial_solve_wit_3_aux. pre_process.
  pose proof (proj1 PreH2) as HY.
  pose proof (rnd_values_length (Z.quot batch_pre 4) X PreH1) as HB.
  entailer!.
Qed.
