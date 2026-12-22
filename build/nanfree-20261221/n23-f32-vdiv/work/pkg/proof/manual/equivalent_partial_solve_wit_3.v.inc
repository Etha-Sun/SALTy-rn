Proof.
 unfold equivalent_partial_solve_wit_3;intro Hpure;unfold equivalent_partial_solve_wit_3_aux;pre_process.
 pose proof(div_values_length (Z.quot batch_pre 4) X Y PreH1)as HL.
 match goal with H:div_related _ _ _ _ |- _ => pose proof H as HREL; destruct HREL as [HLL _] end.
 entailer!.
Qed.
