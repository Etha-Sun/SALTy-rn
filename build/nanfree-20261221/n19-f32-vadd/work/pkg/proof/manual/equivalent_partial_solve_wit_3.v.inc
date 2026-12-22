Proof.
 unfold equivalent_partial_solve_wit_3;intro Hpure;unfold equivalent_partial_solve_wit_3_aux;pre_process.
 pose proof(add_values_length (Z.quot batch_pre 4) X Y ltac:(lia))as HL.
 match goal with H:add_related _ X Y _ |- _ => pose proof H as Hrel; destruct Hrel as [HLL _] end.
 entailer!.
Qed.
