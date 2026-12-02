Proof.
 unfold test_rvv_partial_solve_wit_25. intro Hpure. unfold test_rvv_partial_solve_wit_25_aux. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 try replace(i+ -vl)with(i-vl)in * by lia.
 csimpl;entailer!;try lia.
 match goal with
 |- FloatArray.undef_full ?p ?n |-- FloatArray.undef_full ?q ?k ** FloatArray.undef_full ?r ?rest =>
 replace q with p by lia;
 replace r with(p+k*4)by lia;
 replace rest with(n-k)by lia;
 pose proof(FloatArray.undef_full_split_to_undef_full p k n ltac:(lia))as HS;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in HS;exact HS
 end.
Qed.
