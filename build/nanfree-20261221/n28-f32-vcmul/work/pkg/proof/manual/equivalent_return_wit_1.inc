Proof.
 unfold equivalent_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Hr1:retval=1)by(exact(cm_cmp_one 0 (Z.quot batch_pre 4) X Y Lr_2 retval ltac:(lia) PreH5 PreH2)).
 assert(Hr2:retval_2=1)by(exact(cm_cmp_one 1 (Z.quot batch_pre 4) X Y Li_2 retval_2 ltac:(lia) PreH6 PreH1)).
 subst retval retval_2.
 assert(O1:outputs_related (Z.quot batch_pre 4) Lr_2 (cm_piece 0 0 (Z.quot batch_pre 4) (Z.quot batch_pre 4) X Y))
  by(apply cm_fp_eqv_related;[lia|exact PreH5]).
 assert(O2:outputs_related (Z.quot batch_pre 4) Li_2 (cm_piece 1 0 (Z.quot batch_pre 4) (Z.quot batch_pre 4) X Y))
  by(apply cm_fp_eqv_related;[lia|exact PreH6]).
 Exists Li_2. Exists (cm_piece 1 0 (Z.quot batch_pre 4) (Z.quot batch_pre 4) X Y).
 Exists Lr_2. Exists (cm_piece 0 0 (Z.quot batch_pre 4) (Z.quot batch_pre 4) X Y).
 entailer!.
Qed.
