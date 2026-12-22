Proof.
 unfold test_rvv_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(n_2=0)by lia;subst n_2.
 rewrite Z.sub_0_r,FloatArray.undef_full_empty. entailer!.
Qed.
