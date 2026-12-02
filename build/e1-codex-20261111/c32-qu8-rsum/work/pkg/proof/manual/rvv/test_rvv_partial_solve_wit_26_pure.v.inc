Proof. unfold test_rvv_partial_solve_wit_26_pure; left; pre_process;
try unfold UndefStructPredvuint8m2_t,UndefStructPredvuint16m4_t,UndefStructPredvuint32m1_t;
rvv_sizes;rewrite ?Z.mul_1_r in *.
entailer_with ltac:(assumption || reflexivity || lia).
Qed.
