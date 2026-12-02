Proof.
 unfold equivalent_partial_solve_wit_1;intro Hpure;unfold equivalent_partial_solve_wit_1_aux.
 pre_process. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 entailer!. apply scalar_to_array.
Qed.
