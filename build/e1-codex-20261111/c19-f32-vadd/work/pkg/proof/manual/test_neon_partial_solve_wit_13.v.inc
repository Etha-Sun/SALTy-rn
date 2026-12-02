Proof.
 unfold test_neon_partial_solve_wit_13; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 entailer!; cbn [UndefStructPredfloat32x4_t UndefStructPredfloat32x2_t]; entailer!.
all: try (unfold UndefStructPredfloat32x4_t; csimpl; entailer!).
all: try (unfold UndefStructPredfloat32x2_t; csimpl; entailer!).
Qed.
