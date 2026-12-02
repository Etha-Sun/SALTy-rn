Proof.
 unfold equivalent_partial_solve_wit_2;intro Hpure;unfold equivalent_partial_solve_wit_2_aux.
 pre_process. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 cbn [singleton32 Znth same_bits] in *. entailer!.
 apply (array_to_scalar input_b_pre (c::nil) (of32 0)).
all: apply Z.quot_pos;lia.
Qed.
