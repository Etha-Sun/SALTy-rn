Proof. unfold test_rvv_partial_solve_wit_61; pre_process;
try unfold UndefStructPredvuint8m2_t,UndefStructPredvuint16m4_t,UndefStructPredvuint32m1_t;
rvv_sizes;rewrite ?Z.mul_1_r in *.
pose proof (rvv_vsl_small @N@ vf batch ltac:(assumption) ltac:(lia)) as HVsmall.
entailer_with ltac:(assumption || reflexivity || lia); try apply UCharArray.full_to_undef_full; try apply UIntArray.full_to_undef_full.
Qed.
