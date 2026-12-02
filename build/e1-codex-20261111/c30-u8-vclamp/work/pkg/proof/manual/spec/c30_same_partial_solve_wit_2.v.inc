Proof.
 unfold c30_same_partial_solve_wit_2;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 fsep_apply(UCharArray.full_split_to_missing_i b_pre (left-1) n_pre Y 0 ltac:(lia)).
 unfold StoreUCharAsElement.storeA.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 c30_list_abs;csimpl;c30_forget;entailer!;lia.
Qed.
