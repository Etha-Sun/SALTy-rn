Proof.
 unfold test_rvv_entail_wit_1. left. pre_process.
 c29_arith.
 Exists T_2 0.
 rewrite c29_out_zero, CharArray.full_empty.
 replace (input_pre - input_pre) with 0 by lia.
 rewrite Z.sub_0_r. entailer!; c29_arith.
Qed.
