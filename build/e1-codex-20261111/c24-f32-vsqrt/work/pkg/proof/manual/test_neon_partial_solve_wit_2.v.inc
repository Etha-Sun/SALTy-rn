Proof. unfold test_neon_partial_solve_wit_2;intro Hpure;unfold test_neon_partial_solve_wit_2_aux;pre_process;
 try pose proof(Z.quot_pos batch_pre 4 ltac:(lia) ltac:(lia));entailer!;lia. Qed.
