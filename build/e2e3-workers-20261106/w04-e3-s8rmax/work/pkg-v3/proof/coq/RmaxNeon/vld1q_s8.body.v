Ltac char_rng v H :=
  match goal with
  | |- context[store_char ?x v] => prop_apply (store_char_range x v); Intros_p H
  end.
Ltac char_ranges_done :=
  try (change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *).
Lemma proof_of_vld1q_s8_safety_wit_1 : vld1q_s8_safety_wit_1.
Proof. unfold vld1q_s8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_2 : vld1q_s8_safety_wit_2.
Proof. unfold vld1q_s8_safety_wit_2; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_3 : vld1q_s8_safety_wit_3.
Proof. unfold vld1q_s8_safety_wit_3; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_4 : vld1q_s8_safety_wit_4.
Proof. unfold vld1q_s8_safety_wit_4; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_5 : vld1q_s8_safety_wit_5.
Proof. unfold vld1q_s8_safety_wit_5; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_6 : vld1q_s8_safety_wit_6.
Proof. unfold vld1q_s8_safety_wit_6; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_7 : vld1q_s8_safety_wit_7.
Proof. unfold vld1q_s8_safety_wit_7; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_8 : vld1q_s8_safety_wit_8.
Proof. unfold vld1q_s8_safety_wit_8; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_9 : vld1q_s8_safety_wit_9.
Proof. unfold vld1q_s8_safety_wit_9; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_10 : vld1q_s8_safety_wit_10.
Proof. unfold vld1q_s8_safety_wit_10; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_11 : vld1q_s8_safety_wit_11.
Proof. unfold vld1q_s8_safety_wit_11; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_12 : vld1q_s8_safety_wit_12.
Proof. unfold vld1q_s8_safety_wit_12; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_13 : vld1q_s8_safety_wit_13.
Proof. unfold vld1q_s8_safety_wit_13; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_14 : vld1q_s8_safety_wit_14.
Proof. unfold vld1q_s8_safety_wit_14; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_15 : vld1q_s8_safety_wit_15.
Proof. unfold vld1q_s8_safety_wit_15; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_safety_wit_16 : vld1q_s8_safety_wit_16.
Proof. unfold vld1q_s8_safety_wit_16; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; try lia. Qed.
Lemma proof_of_vld1q_s8_return_wit_1 : vld1q_s8_return_wit_1.
Proof. unfold vld1q_s8_return_wit_1; intros; repeat match goal with H : ?a = _ |- _ => is_var a; subst a end; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_1_pure : vld1q_s8_partial_solve_wit_1_pure.
Proof. unfold vld1q_s8_partial_solve_wit_1_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_1 : vld1q_s8_partial_solve_wit_1.
Proof. unfold vld1q_s8_partial_solve_wit_1, vld1q_s8_partial_solve_wit_1_aux; intros _; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_2_pure : vld1q_s8_partial_solve_wit_2_pure.
Proof. unfold vld1q_s8_partial_solve_wit_2_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_2 : vld1q_s8_partial_solve_wit_2.
Proof. unfold vld1q_s8_partial_solve_wit_2, vld1q_s8_partial_solve_wit_2_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_3_pure : vld1q_s8_partial_solve_wit_3_pure.
Proof. unfold vld1q_s8_partial_solve_wit_3_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_3 : vld1q_s8_partial_solve_wit_3.
Proof. unfold vld1q_s8_partial_solve_wit_3, vld1q_s8_partial_solve_wit_3_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_4_pure : vld1q_s8_partial_solve_wit_4_pure.
Proof. unfold vld1q_s8_partial_solve_wit_4_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_4 : vld1q_s8_partial_solve_wit_4.
Proof. unfold vld1q_s8_partial_solve_wit_4, vld1q_s8_partial_solve_wit_4_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_5_pure : vld1q_s8_partial_solve_wit_5_pure.
Proof. unfold vld1q_s8_partial_solve_wit_5_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_5 : vld1q_s8_partial_solve_wit_5.
Proof. unfold vld1q_s8_partial_solve_wit_5, vld1q_s8_partial_solve_wit_5_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_6_pure : vld1q_s8_partial_solve_wit_6_pure.
Proof. unfold vld1q_s8_partial_solve_wit_6_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_6 : vld1q_s8_partial_solve_wit_6.
Proof. unfold vld1q_s8_partial_solve_wit_6, vld1q_s8_partial_solve_wit_6_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_7_pure : vld1q_s8_partial_solve_wit_7_pure.
Proof. unfold vld1q_s8_partial_solve_wit_7_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_7 : vld1q_s8_partial_solve_wit_7.
Proof. unfold vld1q_s8_partial_solve_wit_7, vld1q_s8_partial_solve_wit_7_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_8_pure : vld1q_s8_partial_solve_wit_8_pure.
Proof. unfold vld1q_s8_partial_solve_wit_8_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_8 : vld1q_s8_partial_solve_wit_8.
Proof. unfold vld1q_s8_partial_solve_wit_8, vld1q_s8_partial_solve_wit_8_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_9_pure : vld1q_s8_partial_solve_wit_9_pure.
Proof. unfold vld1q_s8_partial_solve_wit_9_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_9 : vld1q_s8_partial_solve_wit_9.
Proof. unfold vld1q_s8_partial_solve_wit_9, vld1q_s8_partial_solve_wit_9_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_10_pure : vld1q_s8_partial_solve_wit_10_pure.
Proof. unfold vld1q_s8_partial_solve_wit_10_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_10 : vld1q_s8_partial_solve_wit_10.
Proof. unfold vld1q_s8_partial_solve_wit_10, vld1q_s8_partial_solve_wit_10_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_11_pure : vld1q_s8_partial_solve_wit_11_pure.
Proof. unfold vld1q_s8_partial_solve_wit_11_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_11 : vld1q_s8_partial_solve_wit_11.
Proof. unfold vld1q_s8_partial_solve_wit_11, vld1q_s8_partial_solve_wit_11_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_12_pure : vld1q_s8_partial_solve_wit_12_pure.
Proof. unfold vld1q_s8_partial_solve_wit_12_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_12 : vld1q_s8_partial_solve_wit_12.
Proof. unfold vld1q_s8_partial_solve_wit_12, vld1q_s8_partial_solve_wit_12_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_13_pure : vld1q_s8_partial_solve_wit_13_pure.
Proof. unfold vld1q_s8_partial_solve_wit_13_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_13 : vld1q_s8_partial_solve_wit_13.
Proof. unfold vld1q_s8_partial_solve_wit_13, vld1q_s8_partial_solve_wit_13_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_14_pure : vld1q_s8_partial_solve_wit_14_pure.
Proof. unfold vld1q_s8_partial_solve_wit_14_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_14 : vld1q_s8_partial_solve_wit_14.
Proof. unfold vld1q_s8_partial_solve_wit_14, vld1q_s8_partial_solve_wit_14_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_15_pure : vld1q_s8_partial_solve_wit_15_pure.
Proof. unfold vld1q_s8_partial_solve_wit_15_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_15 : vld1q_s8_partial_solve_wit_15.
Proof. unfold vld1q_s8_partial_solve_wit_15, vld1q_s8_partial_solve_wit_15_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_16_pure : vld1q_s8_partial_solve_wit_16_pure.
Proof. unfold vld1q_s8_partial_solve_wit_16_pure; intros; entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_16 : vld1q_s8_partial_solve_wit_16.
Proof. unfold vld1q_s8_partial_solve_wit_16, vld1q_s8_partial_solve_wit_16_aux; intros _; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
Lemma proof_of_vld1q_s8_partial_solve_wit_17 : vld1q_s8_partial_solve_wit_17.
Proof. unfold vld1q_s8_partial_solve_wit_17; intros; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try lia. Qed.
