Proof.
 unfold test_neon_return_wit_9. left. pre_process. c29_arith.
 replace k with batch_pre by lia.
 try rewrite CharArray.undef_full_empty.
 c29_abs_arrays. entailer!.
Qed.
