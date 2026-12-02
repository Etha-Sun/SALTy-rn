Lemma proof_of_test_neon_partial_solve_wit_16 : test_neon_partial_solve_wit_16.
Proof. unfold test_neon_partial_solve_wit_16; intro Hpure; unfold test_neon_partial_solve_wit_16_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (HB:3<=Z.quot batch 4) by (eapply tail3;eauto;lia).
 entailer!;try lia.
Qed.
