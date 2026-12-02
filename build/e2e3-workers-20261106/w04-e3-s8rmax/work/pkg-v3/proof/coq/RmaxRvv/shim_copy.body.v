Lemma proof_of_qcp_p_copy_vint8m8_t_safety_wit_1 : qcp_p_copy_vint8m8_t_safety_wit_1.
Proof. unfold qcp_p_copy_vint8m8_t_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_safety_wit_2 : qcp_p_copy_vint8m8_t_safety_wit_2.
Proof. unfold qcp_p_copy_vint8m8_t_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_entail_wit_1 : qcp_p_copy_vint8m8_t_entail_wit_1.
Proof.
  unfold qcp_p_copy_vint8m8_t_entail_wit_1; left; intros.
  match goal with |- _ ** CharArray.full ?p ?n ?l |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  Intros.
  rewrite <- (rv_copy_init V W @N@) by assumption.
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_entail_wit_2 : qcp_p_copy_vint8m8_t_entail_wit_2.
Proof.
  unfold qcp_p_copy_vint8m8_t_entail_wit_2; left; intros.
  match goal with |- CharArray.full ?p ?n ?l ** _ |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  match goal with |- _ ** CharArray.full ?p ?n ?l |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  Intros.
  match goal with H1 : Zlength (replace_Znth _ _ _) = _ |- _ => rewrite Zlength_replace_Znth in H1 end.
  assert (HW : @N@ <= Zlength W) by (eapply (rv_copy_len V W @N@ i); [eassumption | lia | eassumption]).
  rewrite (rv_copy_step V W @N@ i) by (try assumption; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_return_wit_1 : qcp_p_copy_vint8m8_t_return_wit_1.
Proof.
  unfold qcp_p_copy_vint8m8_t_return_wit_1; left; intros.
  match goal with |- CharArray.full ?p ?n ?l ** _ |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  Intros.
  assert (Hi : i = @N@) by lia. subst i.
  rewrite rv_copy_final by assumption.
  entailer!.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_partial_solve_wit_1 : qcp_p_copy_vint8m8_t_partial_solve_wit_1.
Proof.
  unfold qcp_p_copy_vint8m8_t_partial_solve_wit_1; intros.
  match goal with |- CharArray.full ?p ?n ?l ** _ |-- _ =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_partial_solve_wit_2 : qcp_p_copy_vint8m8_t_partial_solve_wit_2.
Proof.
  unfold qcp_p_copy_vint8m8_t_partial_solve_wit_2; intros.
  match goal with |- _ ** CharArray.full ?p ?n ?l |-- _ =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
all: try apply store_char_undef_store_char.
Qed.
