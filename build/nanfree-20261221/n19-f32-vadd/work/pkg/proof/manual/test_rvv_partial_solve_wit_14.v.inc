Proof.
 unfold test_rvv_partial_solve_wit_14;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 sep_apply(UIntArray.full_to_undef_full &( &( "a0") ->ₛ "s") @M@
 (rv_vle_f32_list vl0 (sublist (Z.quot batch_pre 4-n-vl0)(Z.quot batch_pre 4+3)X) ++ Ta)).
 entailer!.
Qed.
