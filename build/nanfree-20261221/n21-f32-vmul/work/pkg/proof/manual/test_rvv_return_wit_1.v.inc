Proof.
 unfold test_rvv_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(n=0)by lia;subst n.
 replace k with(Z.quot batch_pre 4)by lia.
 rewrite FloatArray.undef_full_empty. entailer!.
Qed.
