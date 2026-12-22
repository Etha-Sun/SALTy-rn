Proof.
 unfold test_neon_partial_solve_wit_16; intro Hpure; unfold test_neon_partial_solve_wit_16_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
 subst batch; cbn in *; try congruence; entailer!; try lia;
 try (apply FloatArray.undef_full_split_to_undef_full;lia).
Qed.
