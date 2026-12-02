Lemma proof_of_qcp_p_vmv_x_s_i8m1_i8_safety_wit_1 : qcp_p_vmv_x_s_i8m1_i8_safety_wit_1.
Proof. unfold qcp_p_vmv_x_s_i8m1_i8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_p_vmv_x_s_i8m1_i8_return_wit_1 : qcp_p_vmv_x_s_i8m1_i8_return_wit_1.
Proof. unfold qcp_p_vmv_x_s_i8m1_i8_return_wit_1; intros; entailer!. Qed.
Lemma proof_of_qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1 : qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1.
Proof.
  unfold qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1; intros.
  match goal with |- CharArray.full ?p ?n _ |-- _ =>
    prop_apply (CharArray.full_Zlength p n B);
    Intros;
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p 0 n B 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
Qed.
