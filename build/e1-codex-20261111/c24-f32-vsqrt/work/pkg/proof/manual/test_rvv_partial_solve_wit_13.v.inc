Proof. unfold test_rvv_partial_solve_wit_13;intro Hpure;unfold test_rvv_partial_solve_wit_13_aux;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 replace(i+-vl)with(i-vl)by lia.
 replace(n-i+vl)with vl by lia. entailer!;lia.
Qed.
