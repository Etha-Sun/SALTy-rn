Proof.
 unfold test_neon_partial_solve_wit_10; intro Hpure; unfold test_neon_partial_solve_wit_10_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 sep_apply (FloatArray.full_to_mixed_full input_a_pre (Z.quot batch_pre 4+3) X).
 unfold some_all. entailer!;
 try pose proof (Z.quot_rem batch 4 ltac:(lia)); try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try lia; cbn [UndefStructPredfloat32x4_t]; entailer!.
all: try (unfold UndefStructPredfloat32x4_t; csimpl; entailer!).
all: try (unfold UndefStructPredfloat32x2_t; csimpl; entailer!).
Qed.
