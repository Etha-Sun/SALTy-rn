Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_safety_wit_1 : qcp_p_vmax_vv_i8m8_tu_safety_wit_1.
Proof. unfold qcp_p_vmax_vv_i8m8_tu_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_safety_wit_2 : qcp_p_vmax_vv_i8m8_tu_safety_wit_2.
Proof. unfold qcp_p_vmax_vv_i8m8_tu_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_1 : qcp_p_vmax_vv_i8m8_tu_entail_wit_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_1; right; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try apply rv_sublist_0_0.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  rewrite <- (rv_vmax_app Mv Yv a3 i @N@ (Znth i Yv 0))
    by (try assumption; try lia; destruct (Z_lt_dec i a3); unfold zmax; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  rewrite <- (rv_vmax_app Mv Yv a3 i @N@ (Znth i Mv 0))
    by (try assumption; try lia; destruct (Z_lt_dec i a3); unfold zmax; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  rewrite <- (rv_vmax_app Mv Yv a3 i @N@ (Znth i Mv 0))
    by (try assumption; try lia; destruct (Z_lt_dec i a3); unfold zmax; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_return_wit_1 : qcp_p_vmax_vv_i8m8_tu_return_wit_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_return_wit_1; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  assert (Hi : i = @N@) by lia. subst i.
  rewrite (rv_vmax_full Mv Yv a3 @N@) by assumption.
  match goal with |- context[CharArray.undef_seg ?p ?a ?a] => rewrite (CharArray.undef_seg_empty p a) end.
  entailer!.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1; intros a3 a2 a1 a0 r Yv Mv i; intros.
  match goal with |- context[CharArray.full ?p @N@ Mv] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i @N@ Mv 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2; intros a3 a2 a1 a0 r Yv Mv i; intros.
  match goal with |- context[CharArray.full ?p @N@ Yv] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i @N@ Yv 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3; intros.
  match goal with |- context[CharArray.undef_seg ?p i @N@] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i @N@)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4; intros.
  match goal with |- context[CharArray.undef_seg ?p i @N@] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i @N@)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5; intros.
  match goal with |- context[CharArray.undef_seg ?p i @N@] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i @N@)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
