Proof. unfold test_rvv_partial_solve_wit_27; intro Hpure;unfold test_rvv_partial_solve_wit_27_aux; pre_process;
try unfold UndefStructPredvuint8m2_t,UndefStructPredvuint16m4_t,UndefStructPredvuint32m1_t;
rvv_sizes;rewrite ?Z.mul_1_r in *.
entailer_with ltac:(assumption || reflexivity || lia); try apply UCharArray.full_to_undef_full; try apply UIntArray.full_to_undef_full.
Qed.
