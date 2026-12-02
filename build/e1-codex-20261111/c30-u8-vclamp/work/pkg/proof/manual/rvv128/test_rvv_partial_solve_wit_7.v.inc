Proof.
 unfold test_rvv_partial_solve_wit_7;intro H;clear H;unfold test_rvv_partial_solve_wit_7_aux.
 intros. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 
 c30_list_abs;c30_forget;entailer!;lia.
Qed.
