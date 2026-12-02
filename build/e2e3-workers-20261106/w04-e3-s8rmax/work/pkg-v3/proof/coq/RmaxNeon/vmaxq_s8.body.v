Ltac char_rng v H :=
  match goal with
  | |- context[store_char ?x v] => prop_apply (store_char_range x v); Intros_p H
  end.
Ltac char_ranges_done :=
  try (change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *).
Lemma proof_of_vmaxq_s8_return_wit_1 : vmaxq_s8_return_wit_1.
Proof. unfold vmaxq_s8_return_wit_1; intros; repeat match goal with H : ?a = _ |- _ => is_var a; subst a end; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_1_pure : vmaxq_s8_partial_solve_wit_1_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_1_pure; left; intros; try (char_rng b0 Hr0); try (char_rng a0 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_1 : vmaxq_s8_partial_solve_wit_1.
Proof. unfold vmaxq_s8_partial_solve_wit_1, vmaxq_s8_partial_solve_wit_1_aux; intros _; intros; try (char_rng b0 Hr0); try (char_rng a0 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_2_pure : vmaxq_s8_partial_solve_wit_2_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_2_pure; left; intros; try (char_rng b1 Hr0); try (char_rng a1 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_2 : vmaxq_s8_partial_solve_wit_2.
Proof. unfold vmaxq_s8_partial_solve_wit_2, vmaxq_s8_partial_solve_wit_2_aux; intros _; intros; try (char_rng b1 Hr0); try (char_rng a1 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_3_pure : vmaxq_s8_partial_solve_wit_3_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_3_pure; left; intros; try (char_rng b2 Hr0); try (char_rng a2 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_3 : vmaxq_s8_partial_solve_wit_3.
Proof. unfold vmaxq_s8_partial_solve_wit_3, vmaxq_s8_partial_solve_wit_3_aux; intros _; intros; try (char_rng b2 Hr0); try (char_rng a2 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_4_pure : vmaxq_s8_partial_solve_wit_4_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_4_pure; left; intros; try (char_rng b3 Hr0); try (char_rng a3 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_4 : vmaxq_s8_partial_solve_wit_4.
Proof. unfold vmaxq_s8_partial_solve_wit_4, vmaxq_s8_partial_solve_wit_4_aux; intros _; intros; try (char_rng b3 Hr0); try (char_rng a3 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_5_pure : vmaxq_s8_partial_solve_wit_5_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_5_pure; left; intros; try (char_rng b4 Hr0); try (char_rng a4 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_5 : vmaxq_s8_partial_solve_wit_5.
Proof. unfold vmaxq_s8_partial_solve_wit_5, vmaxq_s8_partial_solve_wit_5_aux; intros _; intros; try (char_rng b4 Hr0); try (char_rng a4 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_6_pure : vmaxq_s8_partial_solve_wit_6_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_6_pure; left; intros; try (char_rng b5 Hr0); try (char_rng a5 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_6 : vmaxq_s8_partial_solve_wit_6.
Proof. unfold vmaxq_s8_partial_solve_wit_6, vmaxq_s8_partial_solve_wit_6_aux; intros _; intros; try (char_rng b5 Hr0); try (char_rng a5 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_7_pure : vmaxq_s8_partial_solve_wit_7_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_7_pure; left; intros; try (char_rng b6 Hr0); try (char_rng a6 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_7 : vmaxq_s8_partial_solve_wit_7.
Proof. unfold vmaxq_s8_partial_solve_wit_7, vmaxq_s8_partial_solve_wit_7_aux; intros _; intros; try (char_rng b6 Hr0); try (char_rng a6 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_8_pure : vmaxq_s8_partial_solve_wit_8_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_8_pure; left; intros; try (char_rng b7 Hr0); try (char_rng a7 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_8 : vmaxq_s8_partial_solve_wit_8.
Proof. unfold vmaxq_s8_partial_solve_wit_8, vmaxq_s8_partial_solve_wit_8_aux; intros _; intros; try (char_rng b7 Hr0); try (char_rng a7 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_9_pure : vmaxq_s8_partial_solve_wit_9_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_9_pure; left; intros; try (char_rng b8 Hr0); try (char_rng a8 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_9 : vmaxq_s8_partial_solve_wit_9.
Proof. unfold vmaxq_s8_partial_solve_wit_9, vmaxq_s8_partial_solve_wit_9_aux; intros _; intros; try (char_rng b8 Hr0); try (char_rng a8 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_10_pure : vmaxq_s8_partial_solve_wit_10_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_10_pure; left; intros; try (char_rng b9 Hr0); try (char_rng a9 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_10 : vmaxq_s8_partial_solve_wit_10.
Proof. unfold vmaxq_s8_partial_solve_wit_10, vmaxq_s8_partial_solve_wit_10_aux; intros _; intros; try (char_rng b9 Hr0); try (char_rng a9 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_11_pure : vmaxq_s8_partial_solve_wit_11_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_11_pure; left; intros; try (char_rng b10 Hr0); try (char_rng a10 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_11 : vmaxq_s8_partial_solve_wit_11.
Proof. unfold vmaxq_s8_partial_solve_wit_11, vmaxq_s8_partial_solve_wit_11_aux; intros _; intros; try (char_rng b10 Hr0); try (char_rng a10 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_12_pure : vmaxq_s8_partial_solve_wit_12_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_12_pure; left; intros; try (char_rng b11 Hr0); try (char_rng a11 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_12 : vmaxq_s8_partial_solve_wit_12.
Proof. unfold vmaxq_s8_partial_solve_wit_12, vmaxq_s8_partial_solve_wit_12_aux; intros _; intros; try (char_rng b11 Hr0); try (char_rng a11 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_13_pure : vmaxq_s8_partial_solve_wit_13_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_13_pure; left; intros; try (char_rng b12 Hr0); try (char_rng a12 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_13 : vmaxq_s8_partial_solve_wit_13.
Proof. unfold vmaxq_s8_partial_solve_wit_13, vmaxq_s8_partial_solve_wit_13_aux; intros _; intros; try (char_rng b12 Hr0); try (char_rng a12 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_14_pure : vmaxq_s8_partial_solve_wit_14_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_14_pure; left; intros; try (char_rng b13 Hr0); try (char_rng a13 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_14 : vmaxq_s8_partial_solve_wit_14.
Proof. unfold vmaxq_s8_partial_solve_wit_14, vmaxq_s8_partial_solve_wit_14_aux; intros _; intros; try (char_rng b13 Hr0); try (char_rng a13 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_15_pure : vmaxq_s8_partial_solve_wit_15_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_15_pure; left; intros; try (char_rng b14 Hr0); try (char_rng a14 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_15 : vmaxq_s8_partial_solve_wit_15.
Proof. unfold vmaxq_s8_partial_solve_wit_15, vmaxq_s8_partial_solve_wit_15_aux; intros _; intros; try (char_rng b14 Hr0); try (char_rng a14 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_16_pure : vmaxq_s8_partial_solve_wit_16_pure.
Proof. unfold vmaxq_s8_partial_solve_wit_16_pure; left; intros; try (char_rng b15 Hr0); try (char_rng a15 Hr1); char_ranges_done; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_16 : vmaxq_s8_partial_solve_wit_16.
Proof. unfold vmaxq_s8_partial_solve_wit_16, vmaxq_s8_partial_solve_wit_16_aux; intros _; intros; try (char_rng b15 Hr0); try (char_rng a15 Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vmaxq_s8_partial_solve_wit_17 : vmaxq_s8_partial_solve_wit_17.
Proof. unfold vmaxq_s8_partial_solve_wit_17; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
