Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof. unfold equivalent_partial_solve_wit_3; intro Hpure;unfold equivalent_partial_solve_wit_3_aux; pre_process.
 pose proof (min_values_length (Z.quot batch_pre 4) X Y PreH1) as HL.
 pose proof (neon_min_values_length 1 (Z.quot batch_pre 4) X Y PreH1) as HN.
 entailer!.
Qed.
