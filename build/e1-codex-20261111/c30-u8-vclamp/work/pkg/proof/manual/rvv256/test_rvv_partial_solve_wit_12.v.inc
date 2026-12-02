Proof.
 unfold test_rvv_partial_solve_wit_12;intro H;clear H;unfold test_rvv_partial_solve_wit_12_aux.
 intros. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. c30_list_abs;csimpl.
 fsep_apply (UCharArray.undef_full_split_to_undef_full out_ptr vl (batch_pre-k) ltac:(lia)).
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. csimpl.
 c30_forget;entailer!;lia.
Qed.
