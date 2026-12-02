Lemma proof_of_qcp_lane8_safety_wit_1 : qcp_lane8_safety_wit_1.
Proof. unfold qcp_lane8_safety_wit_1; intros; entailer!. Qed.
Lemma proof_of_qcp_lane8_safety_wit_2 : qcp_lane8_safety_wit_2.
Proof. unfold qcp_lane8_safety_wit_2; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_lane8_safety_wit_3 : qcp_lane8_safety_wit_3.
Proof. unfold qcp_lane8_safety_wit_3; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_lane8_return_wit_1 : qcp_lane8_return_wit_1.
Proof.
  unfold qcp_lane8_return_wit_1; left; intros; entailer!.
  all: pose proof (signed_Lastnbits_range (Z.shiftr w_pre (8 * k_pre)) 8 ltac:(lia)) as H.
  all: replace (2 ^ (8 - 1)) with 128 in H by reflexivity.
  all: try (unfold lane8; reflexivity).
  all: try lia.
Qed.
