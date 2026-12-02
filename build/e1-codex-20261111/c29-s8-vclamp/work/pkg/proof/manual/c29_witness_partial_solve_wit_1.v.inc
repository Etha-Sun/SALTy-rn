Proof.
 unfold c29_witness_partial_solve_wit_1. intro Hpure; clear Hpure; unfold c29_witness_partial_solve_wit_1_aux. 
 pre_process. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 rewrite ?Z.add_0_r. entailer!;
 try reflexivity; try apply addr_of_LE_var_not_zero;
 try (apply c29_minvl_ok;lia); try lia.
Qed.
