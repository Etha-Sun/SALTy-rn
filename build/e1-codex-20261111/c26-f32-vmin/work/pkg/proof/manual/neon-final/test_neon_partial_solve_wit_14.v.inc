Lemma proof_of_test_neon_partial_solve_wit_14 : test_neon_partial_solve_wit_14.
Proof. unfold test_neon_partial_solve_wit_14; intro Hpure; unfold test_neon_partial_solve_wit_14_aux; pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (HB:2<=Z.quot batch 4) by (eapply tail2;eauto;lia).
 entailer!;try lia.
Qed.
