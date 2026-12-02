Proof.
 unfold equivalent_partial_solve_wit_3. intro Hpure.
 unfold equivalent_partial_solve_wit_3_aux. pre_process.
 pose proof (max_values_length 0 (batch_pre ÷ 4) X B PreH1).
 pose proof (max_values_length 1 (batch_pre ÷ 4) X B PreH1).
 entailer!.
Qed.
