Proof.
 unfold test_neon_partial_solve_wit_12;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 sep_apply(UIntArray.full_to_undef_full &( &( "vy_lo") ->ₛ "s") 2 (n_vget_low_f32(n_vsqrtq_f32 R))).
 entailer!.
Qed.
