Proof. unfold test_rvv_entail_wit_7_3;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
Exists C_2. entailer!;lia.
Qed.
