Proof. unfold test_neon_partial_solve_wit_17; intro Hpure; unfold test_neon_partial_solve_wit_17_aux; pre_process;
try unfold UndefStructPreduint8x16_t, UndefStructPreduint16x8_t, UndefStructPreduint32x4_t;
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;csimpl;
pose proof (rs_crem2048_le batch_pre ltac:(lia));entailer!;lia.
Qed.
