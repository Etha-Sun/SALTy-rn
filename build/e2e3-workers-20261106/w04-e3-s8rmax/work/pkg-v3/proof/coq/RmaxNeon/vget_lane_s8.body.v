Lemma proof_of_vget_lane_s8_safety_wit_1 : vget_lane_s8_safety_wit_1.
Proof. unfold vget_lane_s8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_vget_lane_s8_return_wit_1 : vget_lane_s8_return_wit_1.
Proof. unfold vget_lane_s8_return_wit_1; intros; entailer!. Qed.
Lemma proof_of_vget_lane_s8_partial_solve_wit_1_pure : vget_lane_s8_partial_solve_wit_1_pure.
Proof. unfold vget_lane_s8_partial_solve_wit_1_pure; intros; entailer!; lia. Qed.
Lemma proof_of_vget_lane_s8_partial_solve_wit_1 : vget_lane_s8_partial_solve_wit_1.
Proof. unfold vget_lane_s8_partial_solve_wit_1, vget_lane_s8_partial_solve_wit_1_aux; intros _; intros; entailer!. Qed.
