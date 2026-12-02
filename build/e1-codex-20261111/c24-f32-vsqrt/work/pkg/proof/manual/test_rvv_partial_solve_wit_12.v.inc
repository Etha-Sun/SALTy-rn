Proof. unfold test_rvv_partial_solve_wit_12; intro Hpure; unfold test_rvv_partial_solve_wit_12_aux; pre_process. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 entailer!; rewrite ?Z.sub_diag in *; rewrite ?Z.rem_0_l, ?Z.quot_0_l in *;
 try lia; try (apply Z.quot_pos;lia); try (apply FloatArray.undef_full_split_to_undef_full;lia).
all: try(unfold UndefStructPredfloat32x4_t;csimpl;entailer!).
all: try(unfold UndefStructPredfloat32x2_t;csimpl;entailer!).
all: try(unfold UndefStructPredvfloat32m8_t;csimpl;entailer!).
Qed.
