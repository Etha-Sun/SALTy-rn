Proof.
 unfold equivalent_partial_solve_wit_3_pure. left. pre_process.
 pose proof(mul_values_length (Z.quot batch_pre 4) X Y PreH1)as HL.
 pose proof PreH2 as [HO _].
 entailer!.
Qed.
