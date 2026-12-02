Proof.
 unfold test_rvv_partial_solve_wit_17;intro Hpure;unfold test_rvv_partial_solve_wit_17_aux;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(n=0)by lia;subst n. rewrite Z.add_0_l. entailer!.
Qed.
