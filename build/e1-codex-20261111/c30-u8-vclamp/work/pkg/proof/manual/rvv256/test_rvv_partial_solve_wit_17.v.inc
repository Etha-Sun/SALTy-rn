Proof.
 unfold test_rvv_partial_solve_wit_17;intro H;clear H;unfold test_rvv_partial_solve_wit_17_aux.
 intros. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. csimpl.
 replace (batch_pre-k) with vl by lia.
 c30_forget;entailer!;lia.
Qed.
