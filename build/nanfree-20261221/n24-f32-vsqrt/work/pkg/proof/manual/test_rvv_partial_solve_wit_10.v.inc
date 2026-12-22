Proof. unfold test_rvv_partial_solve_wit_10;intro Hpure;unfold test_rvv_partial_solve_wit_10_aux;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 replace(i+-vl)with(i-vl)by lia. replace(output_pre+(i-vl+vl)*4)with((output_pre+(i-vl)*4)+vl*4)by ring. entailer!.
 apply FloatArray.undef_full_split_to_undef_full;lia.
Qed.
