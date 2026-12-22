Proof.
 unfold equivalent_partial_solve_wit_3;intro Hpure;unfold equivalent_partial_solve_wit_3_aux;pre_process.
 match goal with H:sub_related _ _ _ _ |- _ => pose proof (proj1 H) as HL2 end.
 pose proof(sub_values_length (Z.quot batch_pre 4) X Y PreH1)as HL.
 entailer!.
Qed.
