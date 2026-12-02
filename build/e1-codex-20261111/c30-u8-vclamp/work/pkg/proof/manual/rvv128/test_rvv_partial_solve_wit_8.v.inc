Proof.
 unfold test_rvv_partial_solve_wit_8;intro H;clear H;unfold test_rvv_partial_solve_wit_8_aux.
 intros. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 unfold UndefStructPredvuint8m8_t.
 rewrite (eval_addr (RE_addr_of (LE_var "vnext")) (FET_alias "vuint8m8_t")).
 c30_list_abs;c30_forget;entailer!;lia.
Qed.
