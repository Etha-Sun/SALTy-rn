(* hand proofs of the bridge verification conditions; any VC not listed here uses the uniform tactic of gen_bridge_body.py *)

Lemma proof_of_compare_outputs_safety_wit_2 : compare_outputs_safety_wit_2.
Proof.
  unfold compare_outputs_safety_wit_2; intros.
  entailer!.
  match goal with H : X = Y |- _ => subst Y end.
  congruence.
Qed.

Lemma proof_of_compare_outputs_partial_solve_wit_1 : compare_outputs_partial_solve_wit_1.
Proof.
  unfold compare_outputs_partial_solve_wit_1; intros.
  prop_apply (char_full_range x_pre batch_pre X).
  prop_apply (char_full_range y_pre batch_pre Y).
  Intros.
  sep_apply (CharArray.full_split_to_missing_i x_pre i batch_pre X 0).
  entailer!.
  all: try apply Z.rem_1_r.
  all: try lia.
Qed.

Lemma proof_of_compare_outputs_partial_solve_wit_2 : compare_outputs_partial_solve_wit_2.
Proof.
  unfold compare_outputs_partial_solve_wit_2; intros.
  prop_apply (char_full_range x_pre batch_pre X).
  prop_apply (char_full_range y_pre batch_pre Y).
  Intros.
  sep_apply (CharArray.full_split_to_missing_i y_pre i batch_pre Y 0).
  entailer!.
  all: try apply Z.rem_1_r.
  all: try lia.
Qed.

Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1; right; intros.
  rewrite !Z.sub_diag, !Z.add_0_l in *.
  entailer!.
  - replace (sublist 0 0 A) with (@nil Z) by reflexivity.
    replace (sublist 0 0 B) with (@nil Z) by reflexivity.
    rewrite !CharArray.full_empty.
    entailer!.
  - apply join_tail16; lia.
  - apply join_tail16; lia.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof.
  unfold equivalent_partial_solve_wit_1; intros _; unfold equivalent_partial_solve_wit_1_aux; intros.
  prop_apply (char_full_range out_rvv_pre batch_pre W2).
  Intros.
  entailer!.
  apply Z.rem_1_r.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof.
  unfold equivalent_partial_solve_wit_2_pure; right; intros.
  rewrite !Z.sub_diag, !Z.add_0_l in *.
  entailer!.
  all: rewrite Zlength_sublist by lia; lia.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof.
  unfold equivalent_partial_solve_wit_2; intros _; unfold equivalent_partial_solve_wit_2_aux; intros.
  prop_apply (char_full_range input_a_pre (batch_pre + 16) A).
  Intros.
  prop_apply (char_full_range input_b_pre (batch_pre + 16) B).
  Intros.
  prop_apply (char_full_range out_avx_pre batch_pre (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 batch_pre A) (sublist 0 batch_pre B))).
  Intros.
  rewrite !Z.sub_diag, !Z.add_0_l.
  replace (input_a_pre + (batch_pre + 16) - (input_a_pre + batch_pre)) with 16 by lia.
  replace (input_b_pre + (batch_pre + 16) - (input_b_pre + batch_pre)) with 16 by lia.
  sep_apply (split_tail16 input_a_pre batch_pre A); [ | lia ].
  sep_apply (split_tail16 input_b_pre batch_pre B); [ | lia ].
  replace (sublist 0 0 A) with (@nil Z) by reflexivity.
  replace (sublist 0 0 B) with (@nil Z) by reflexivity.
  rewrite !CharArray.full_empty.
  entailer!.
  all: bfin.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Proof.
  unfold equivalent_partial_solve_wit_3_pure; right; intros.
  rewrite !Z.sub_diag, !Z.add_0_l in *.
  entailer!.
  all: rewrite Zlength_prelu_list by (rewrite !Zlength_sublist by lia; lia); rewrite Zlength_sublist by lia; lia.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof.
  unfold equivalent_partial_solve_wit_3; intros _; unfold equivalent_partial_solve_wit_3_aux; intros.
  rewrite !Z.sub_diag, !Z.add_0_l in *.
  entailer!.
  all: try (rewrite Zlength_prelu_list by (rewrite !Zlength_sublist by lia; lia); rewrite Zlength_sublist by lia; lia).
  all: bfin.
Qed.
