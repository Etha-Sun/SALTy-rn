Proof.
 unfold test_neon_entail_wit_2. left. pre_process. c29_arith.
 Exists 0. rewrite c29_out_zero,CharArray.full_empty.
 c29_abs_arrays. entailer!;lia.
Qed.
