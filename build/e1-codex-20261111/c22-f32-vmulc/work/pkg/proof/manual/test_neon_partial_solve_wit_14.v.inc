Proof.
 unfold test_neon_partial_solve_wit_14. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 sep_apply UIntArray.full_to_undef_full. entailer!.
Qed.
