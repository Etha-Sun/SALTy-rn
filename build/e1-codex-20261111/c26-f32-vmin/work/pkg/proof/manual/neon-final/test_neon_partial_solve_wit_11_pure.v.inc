Lemma proof_of_test_neon_partial_solve_wit_11_pure : test_neon_partial_solve_wit_11_pure.
Proof. unfold test_neon_partial_solve_wit_11_pure; first [solve [left; pre_process; try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; csimpl;
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof (Z.quot_rem batch 4 ltac:(lia));
 entailer!; try subst input_a; try subst input_b; try subst output;
 repeat match goal with |- context[?p + ?k * 4 - ?p] => replace (p+k*4-p) with (k*4) by lia end;
 rewrite ?Z.quot_mul, ?Z.rem_mul by lia; try lia; try apply UIntArray.full_to_undef_full;
 try (apply FloatArray.undef_full_split_to_undef_full; lia)] | solve [right; pre_process; try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; csimpl;
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof (Z.quot_rem batch 4 ltac:(lia));
 entailer!; try subst input_a; try subst input_b; try subst output;
 repeat match goal with |- context[?p + ?k * 4 - ?p] => replace (p+k*4-p) with (k*4) by lia end;
 rewrite ?Z.quot_mul, ?Z.rem_mul by lia; try lia; try apply UIntArray.full_to_undef_full;
 try (apply FloatArray.undef_full_split_to_undef_full; lia)] | solve [pre_process; try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; csimpl;
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof (Z.quot_rem batch 4 ltac:(lia));
 entailer!; try subst input_a; try subst input_b; try subst output;
 repeat match goal with |- context[?p + ?k * 4 - ?p] => replace (p+k*4-p) with (k*4) by lia end;
 rewrite ?Z.quot_mul, ?Z.rem_mul by lia; try lia; try apply UIntArray.full_to_undef_full;
 try (apply FloatArray.undef_full_split_to_undef_full; lia)]].
Qed.
