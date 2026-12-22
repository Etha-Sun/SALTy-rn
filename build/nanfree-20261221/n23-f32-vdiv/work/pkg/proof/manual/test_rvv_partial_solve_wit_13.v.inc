Proof.
 unfold test_rvv_partial_solve_wit_13. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 fsep_apply (UIntArray.full_to_undef_full &( &( "va" ) ->ₛ "s") @M@ (rv_vle_f32_list @M@ (sublist (Z.quot batch_pre 4-n-@M@) (Z.quot batch_pre 4+3) X) ++ Ta)).
 entailer!.
Qed.
