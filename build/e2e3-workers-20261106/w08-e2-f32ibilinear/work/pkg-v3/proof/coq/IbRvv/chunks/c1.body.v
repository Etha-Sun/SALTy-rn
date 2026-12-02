Ltac shr_norm :=
  repeat match goal with
  | H : context[Z.shiftr ?a 2] |- _ => rewrite (Z.shiftr_div_pow2 a 2 ltac:(lia)) in H; change (2 ^ 2) with 4 in H
  | |- context[Z.shiftr ?a 2] => rewrite (Z.shiftr_div_pow2 a 2 ltac:(lia)); change (2 ^ 2) with 4
  end.
Ltac quot_norm :=
  repeat match goal with
  | H : context[Z.quot ?a ?b] |- _ => rewrite (Z.quot_div_nonneg a b ltac:(lia) ltac:(lia)) in H
  | |- context[Z.quot ?a ?b] => rewrite (Z.quot_div_nonneg a b ltac:(lia) ltac:(lia))
  | H : context[Z.rem ?a ?b] |- _ => rewrite (Z.rem_mod_nonneg a b ltac:(lia) ltac:(lia)) in H
  | |- context[Z.rem ?a ?b] => rewrite (Z.rem_mod_nonneg a b ltac:(lia) ltac:(lia))
  end.
Ltac div_fact1 a :=
  lazymatch goal with
  | _ : a = 4 * (a / 4) + a mod 4 |- _ => fail
  | _ => pose proof (Z.div_mod a 4 ltac:(lia)); pose proof (Z.mod_pos_bound a 4 ltac:(lia))
  end.
Ltac div_facts :=
  repeat match goal with
  | |- context[?a / 4] => div_fact1 a
  | H : context[?a / 4] |- _ => div_fact1 a
  end.
Ltac qr_fact1 a :=
  lazymatch goal with
  | _ : a = 4 * (a ÷ 4) + Z.rem a 4 |- _ => fail
  | _ => pose proof (Z.quot_rem a 4 ltac:(lia)); pose proof (Z.rem_bound_abs a 4 ltac:(lia))
  end.
Ltac qr_facts :=
  repeat (multimatch goal with
  | |- context[?a ÷ 4] => qr_fact1 a
  | H : context[?a ÷ 4] |- _ => qr_fact1 a
  | |- context[Z.rem ?a 4] => qr_fact1 a
  | H : context[Z.rem ?a 4] |- _ => qr_fact1 a
  end).
Ltac arith_tac := first [ lia | (rewrite ?Z.sub_diag, ?Z.rem_0_l, ?Z.quot_0_l by lia; reflexivity) | (unfold two62, two64 in *; quot_norm; div_facts; lia) | (unfold two62, two64 in *; qr_facts; lia) ].
Ltac sub_norm :=
  repeat match goal with
  | H : context[Znth ?i (sublist ?lo ?hi ?l) ?d] |- _ => rewrite Znth_sublist in H by lia
  | |- context[Znth ?i (sublist ?lo ?hi ?l) ?d] => rewrite Znth_sublist by lia
  end.
Ltac safety_tac :=
  entailer_with ltac:(lia); try arith_tac;
  try (rewrite sizeof_float in *; arith_tac).
Ltac geom_facts :=
  repeat match goal with
  | H : ib_geom ?n ?i ?P ?t |- _ =>
      lazymatch goal with
      | _ : 0 <= (P - 1) * (n + i) |- _ => fail
      | _ =>
          let G := fresh "Hgeom" in
          pose proof (ib_geom_facts n i P t H) as G;
          destruct G as (?&?&?&?&?&?)
      end
  end.
Ltac rows_fact1 Hr T off fb q :=
  lazymatch goal with
  | _ : (0 <= ib_addr T off q - fb /\ _) |- _ => fail
  | _ => pose proof (Hr q ltac:(lia))
  end.
Ltac rows_facts :=
  repeat (multimatch goal with
  | Hr : ib_rows_ok ?T ?off ?fb ?n ?m ?P |- context[Znth ?q ?T 0] => rows_fact1 Hr T off fb q
  | Hr : ib_rows_ok ?T ?off ?fb ?n ?m ?P, H : context[Znth ?q ?T 0] |- _ => rows_fact1 Hr T off fb q
  | Hr : ib_rows_ok ?T ?off ?fb ?n ?m ?P, H : context[ib_addr ?T ?off ?q] |- _ => rows_fact1 Hr T off fb q
  end);
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  unfold ib_addr in *.
Ltac rows_facts2 :=
  repeat (multimatch goal with
  | Hi : ?i = ?X + 4 * ?k, Hn : 0 <= ?X - ?fb, Hm : (?X - ?fb) mod 4 = 0 |- _ =>
      lazymatch goal with
      | _ : Z.rem (i - fb) 4 = 0 |- _ => fail
      | _ => let G := fresh "Hao" in
             pose proof (addr_off i X fb k Hi Hn Hm ltac:(lia)) as G; destruct G
      end
  | Hi : ?i = ?X, Hn : 0 <= ?X - ?fb, Hm : (?X - ?fb) mod 4 = 0 |- _ =>
      is_var i;
      lazymatch goal with
      | _ : Z.rem (i - fb) 4 = 0 |- _ => fail
      | _ => let G := fresh "Hao" in
             pose proof (addr_off i X fb 0 ltac:(lia) Hn Hm ltac:(lia)) as G; destruct G
      end
  end).
Ltac out_facts :=
  try (rewrite sizeof_float in *);
  repeat (multimatch goal with
  | Ho : ?o = wrap64 (?o0 + 4 * ?k) |- _ =>
      is_var o; is_var o0;
      lazymatch goal with
      | _ : o = o0 + k * 4 |- _ => fail
      | _ => let G := fresh "Hw" in
             assert (G : o = o0 + k * 4) by (apply (out_wrap o o0 k Ho); unfold two64 in *; lia)
      end
  | Ho : ?o = ?o0 + ?k * 4 |- _ =>
      is_var o; is_var o0;
      lazymatch goal with
      | _ : Z.rem (o - o0) 4 = 0 |- _ => fail
      | _ => let G := fresh "Hoa" in
             pose proof (out_off o o0 k Ho ltac:(lia)) as G; destruct G
      end
  end).
Ltac prod_facts :=
  repeat match goal with
  | H : context[(?P - ?o) * (?n + ?i)] |- _ =>
      lazymatch goal with
      | _ : 0 <= (P - o) * (n + i) |- _ => fail
      | _ =>
          assert (0 <= (P - o) * (n + i)) by (apply Z.mul_nonneg_nonneg; lia);
          assert ((P - o) * (n + i) <= (P - 1) * (n + i)) by (apply Z.mul_le_mono_nonneg_r; lia)
      end
  end.
Ltac pure_core := sub_norm; geom_facts; rows_facts; rows_facts2; prod_facts; out_facts; shr_norm; safety_tac.
Ltac pure_tac := first [ solve [ intros; pure_core ] | solve [ left; intros; pure_core ] | solve [ right; intros; pure_core ] ].
Ltac elem_split :=
  match goal with
  | |- context[PtrArray.missing_i ?p ?i 0 ?n ?l] => sep_apply_l_atomic (PtrArray.full_split_to_missing_i p i n l 0)
  | |- context[FloatArray.missing_i ?p ?i 0 ?n ?l] => match goal with |- context[Znth i l ?d] => sep_apply_l_atomic (FloatArray.full_split_to_missing_i p i n l d) end
  end.
Ltac subst_len := repeat match goal with H : Zlength ?l = ?v |- _ => is_var v; subst v end.
Ltac struct_prep := try (unfold UndefStructPredvfloat32m4_t; csimpl).
Ltac aux_prep := struct_prep; subst_len; geom_facts; rows_facts; rows_facts2; prod_facts; out_facts; shr_norm.
Ltac leaf_prep := try (sub_norm; geom_facts; rows_facts; rows_facts2; prod_facts; out_facts; shr_norm).
Ltac leaf_tac := entailer_with ltac:(lia); leaf_prep; try arith_tac; try (rewrite sizeof_float in *; arith_tac).
Ltac aux_tac := aux_prep; first [ (elem_split; [ dump_pre_spatial; lia | safety_tac ]) | leaf_tac ].
Ltac name_hyps Out :=
  try (match goal with H : Zlength Out = _ |- _ => rename H into HLenT end);
  try (match goal with H : ib_geom _ _ _ _ |- _ => rename H into HGeom end);
  try (match goal with H : ib_rows_ok _ _ _ _ _ _ |- _ => rename H into HRows end).
Ltac name_out o := match goal with H : o = _ |- _ => rename H into HOut end.
Ltac name_alpha ah av :=
  match goal with H : fp32_is ah _ |- _ => rename H into HAh end;
  match goal with H : fp32_is av _ |- _ => rename H into HAv end.
Ltac entail_tac_1 := fail.
Ltac entail_tac_2 := fail.
Ltac entail_tac_3 := fail.
Ltac entail_tac_4 := fail.
Ltac return_tac_1 := fail.

Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_1_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_2_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_3_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_4 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_4.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_4; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_5 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_5.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_5; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_6 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_6.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_6; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_7 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_7.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_7; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_8 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_8.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_8; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_9 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_9.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_9; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_10_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_11_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_12_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_13_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_14_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_15_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_16_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_17_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_18_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_19_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_20_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_21_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_22_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_23_aux; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24_pure : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24 : xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24; intros _; unfold xnn_f32_ibilinear_ukernel__rvv_u4v_partial_solve_wit_24_aux; intros; aux_tac. Qed.
