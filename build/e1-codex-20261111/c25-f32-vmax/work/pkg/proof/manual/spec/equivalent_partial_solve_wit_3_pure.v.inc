Proof.
 unfold equivalent_partial_solve_wit_3_pure. left. pre_process.
 pose proof (max_values_length 0 (batch_pre ÷ 4) X B PreH1).
 pose proof (max_values_length 1 (batch_pre ÷ 4) X B PreH1).
 entailer!.
Qed.
