Lemma proof_of_qcp_p_vle8_v_i8m1_safety_wit_1 : qcp_p_vle8_v_i8m1_safety_wit_1.
Proof. unfold qcp_p_vle8_v_i8m1_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_safety_wit_2 : qcp_p_vle8_v_i8m1_safety_wit_2.
Proof. unfold qcp_p_vle8_v_i8m1_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_entail_wit_1 : qcp_p_vle8_v_i8m1_entail_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m1_entail_wit_1; right; intros; entailer!.
  all: try apply rv_repeat_Z_0.
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_entail_wit_2 : qcp_p_vle8_v_i8m1_entail_wit_2.
Proof.
  unfold qcp_p_vle8_v_i8m1_entail_wit_2; right; intros; entailer!.
  all: try (rewrite repeat_Z_tail by lia; reflexivity).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_return_wit_1 : qcp_p_vle8_v_i8m1_return_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m1_return_wit_1; right; intros.
  assert (Hi : i = @N8@) by lia. subst i.
  Exists (repeat_Z x (@N8@ - 1)).
  entailer!.
  all: try (rewrite rv_Zlength_repeat_Z by lia; reflexivity).
  all: try (rewrite (rv_repeat_Z_cons x @N8@) by lia; cancel).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_partial_solve_wit_1 : qcp_p_vle8_v_i8m1_partial_solve_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m1_partial_solve_wit_1; intros.
  match goal with |- context[CharArray.undef_seg ?p i @N8@] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i @N8@)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
all: try apply Z.rem_1_r.
Qed.
