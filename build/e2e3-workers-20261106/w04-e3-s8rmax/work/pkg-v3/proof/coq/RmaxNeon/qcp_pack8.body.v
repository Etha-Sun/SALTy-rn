Ltac pack8_bounds :=
  match goal with
  | m0 : Z, m1 : Z, m2 : Z, m3 : Z, m4 : Z, m5 : Z, m6 : Z, m7 : Z |- _ =>
    pose proof (unsigned_Lastnbits_range m0 8 ltac:(lia)) as B0;
    pose proof (unsigned_Lastnbits_range m1 8 ltac:(lia)) as B1;
    pose proof (unsigned_Lastnbits_range m2 8 ltac:(lia)) as B2;
    pose proof (unsigned_Lastnbits_range m3 8 ltac:(lia)) as B3;
    pose proof (unsigned_Lastnbits_range m4 8 ltac:(lia)) as B4;
    pose proof (unsigned_Lastnbits_range m5 8 ltac:(lia)) as B5;
    pose proof (unsigned_Lastnbits_range m6 8 ltac:(lia)) as B6;
    pose proof (unsigned_Lastnbits_range m7 8 ltac:(lia)) as B7;
    replace (2 ^ 8) with 256 in * by reflexivity
  end.

Lemma proof_of_qcp_pack8_safety_wit_1 : qcp_pack8_safety_wit_1.
Proof. unfold qcp_pack8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_safety_wit_2 : qcp_pack8_safety_wit_2.
Proof. unfold qcp_pack8_safety_wit_2; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_safety_wit_3 : qcp_pack8_safety_wit_3.
Proof. unfold qcp_pack8_safety_wit_3; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_safety_wit_4 : qcp_pack8_safety_wit_4.
Proof. unfold qcp_pack8_safety_wit_4; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_safety_wit_5 : qcp_pack8_safety_wit_5.
Proof. unfold qcp_pack8_safety_wit_5; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_safety_wit_6 : qcp_pack8_safety_wit_6.
Proof. unfold qcp_pack8_safety_wit_6; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_safety_wit_7 : qcp_pack8_safety_wit_7.
Proof. unfold qcp_pack8_safety_wit_7; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_pack8_return_wit_1 : qcp_pack8_return_wit_1.
Proof.
  unfold qcp_pack8_return_wit_1; left; intros; entailer!.
  unfold pack8.
  pack8_bounds.
  repeat (match goal with
          | |- context[unsigned_last_nbits ?x 64] =>
            rewrite (unsigned_last_nbits_eq x 64) by (split; lia)
          end).
  lia.
Qed.
