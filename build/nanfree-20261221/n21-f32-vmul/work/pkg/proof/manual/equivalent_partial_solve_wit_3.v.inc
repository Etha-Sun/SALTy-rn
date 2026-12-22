Proof.
 unfold equivalent_partial_solve_wit_3;intro Hpure;unfold equivalent_partial_solve_wit_3_aux;pre_process.
 pose proof(mul_values_length (Z.quot batch_pre 4) X Y PreH1)as HL.
 pose proof PreH2 as [HO _].
 entailer!.
Qed.
