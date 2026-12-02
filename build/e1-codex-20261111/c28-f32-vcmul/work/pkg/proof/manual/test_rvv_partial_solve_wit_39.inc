Proof.
 unfold test_rvv_partial_solve_wit_39. intro Hpure. unfold test_rvv_partial_solve_wit_39_aux. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 try replace(i+ -vl)with(i-vl)in * by lia.
 csimpl;entailer!;try lia.
 replace(n-i+vl)with vl by lia. apply derivable1_refl.
Qed.
