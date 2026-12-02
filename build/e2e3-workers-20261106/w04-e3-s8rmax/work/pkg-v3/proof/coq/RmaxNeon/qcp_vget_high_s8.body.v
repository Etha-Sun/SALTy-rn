Ltac char_rng v H :=
  match goal with
  | |- context[store_char ?x v] => prop_apply (store_char_range x v); Intros_p H
  end.
Lemma proof_of_qcp_vget_high_s8_return_wit_1 : qcp_vget_high_s8_return_wit_1.
Proof. unfold qcp_vget_high_s8_return_wit_1; intros; entailer!. Qed.
Lemma proof_of_qcp_vget_high_s8_partial_solve_wit_1_pure : qcp_vget_high_s8_partial_solve_wit_1_pure.
Proof.
  unfold qcp_vget_high_s8_partial_solve_wit_1_pure; left;
    intros ap a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0.
  char_rng a8 H8. char_rng a9 H9. char_rng a10 H10. char_rng a11 H11.
  char_rng a12 H12. char_rng a13 H13. char_rng a14 H14. char_rng a15 H15.
  change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *.
  entailer!.
Qed.
Lemma proof_of_qcp_vget_high_s8_partial_solve_wit_1 : qcp_vget_high_s8_partial_solve_wit_1.
Proof.
  unfold qcp_vget_high_s8_partial_solve_wit_1, qcp_vget_high_s8_partial_solve_wit_1_aux;
    intros _; intros ap a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0.
  char_rng a8 H8. char_rng a9 H9. char_rng a10 H10. char_rng a11 H11.
  char_rng a12 H12. char_rng a13 H13. char_rng a14 H14. char_rng a15 H15.
  change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *.
  entailer!.
Qed.
