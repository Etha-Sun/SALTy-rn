Proof. unfold equivalent_partial_solve_wit_2; intro Hpure; unfold equivalent_partial_solve_wit_2_aux; pre_process. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 try pose proof(Z.quot_pos batch_pre 4 ltac:(lia) ltac:(lia));
 try pose proof(Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof(Z.quot_pos batch 4 ltac:(lia) ltac:(lia));
 try pose proof(Z.quot_rem batch 4 ltac:(lia));
 try (unfold UndefStructPredfloat32x4_t, UndefStructPredfloat32x2_t);
 try (unfold UndefStructPredvfloat32m8_t);
 try csimpl;
 entailer!; rewrite ?Z.sub_diag in *; rewrite ?Z.rem_0_l, ?Z.quot_0_l in *;
 try lia; try (apply Z.quot_pos;lia); try (apply FloatArray.undef_full_split_to_undef_full;lia).
all: try(unfold UndefStructPredfloat32x4_t;csimpl;entailer!).
all: try(unfold UndefStructPredfloat32x2_t;csimpl;entailer!).
all: try(unfold UndefStructPredvfloat32m8_t;csimpl;entailer!).
Qed.
