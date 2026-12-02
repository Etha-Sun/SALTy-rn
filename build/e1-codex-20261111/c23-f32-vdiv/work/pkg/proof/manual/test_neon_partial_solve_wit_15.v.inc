Proof.
 unfold test_neon_partial_solve_wit_15; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 remember (n_vdivq_f32 R R_2) as R_3 eqn:HDIV in *.
 sep_apply (UIntArray.full_to_undef_full &( &( "vacc_lo") ->ₛ "s") 2 (n_vget_low_f32 R_3)).
 entailer!.
Qed.
