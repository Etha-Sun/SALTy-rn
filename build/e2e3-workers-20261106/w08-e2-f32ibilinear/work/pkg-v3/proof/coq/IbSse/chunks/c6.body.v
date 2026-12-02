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
Ltac struct_prep := try (unfold UndefStructPred__m128; csimpl).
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
Ltac entail_tac_5_1 := fail.
Ltac entail_tac_5_2 := fail.
Ltac entail_tac_5_3 := fail.
Ltac entail_tac_5_4 := fail.
Ltac entail_tac_5_5 := fail.
Ltac entail_tac_6_1 := fail.
Ltac entail_tac_6_2 := fail.
Ltac entail_tac_6_3 := fail.
Ltac entail_tac_6_4 := fail.
Ltac entail_tac_6_5 := fail.
Ltac return_tac_2 := fail.
Ltac return_tac_3 := fail.
Ltac return_tac_4 := fail.
Ltac return_tac_5 := fail.
Ltac which_implies_tac_1 := fail.

Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_7 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_7.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_7; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_23 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_23.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_23; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_39 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_39.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_39; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_55 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_55.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_55; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_71 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_71.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_71; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_entail_wit_5_4 : xnn_f32_ibilinear_ukernel__sse_u8_entail_wit_5_4.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_entail_wit_5_4; intros; 
right. intros.
name_hyps Out.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
assert (Hk0 : 0 <= output_pixels_pre - output_pixels) by lia.
assert (Hk1 : output_pixels_pre - output_pixels < output_pixels_pre) by lia.
assert (S0 : Znth 0 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 0) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (S1 : Znth 1 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 1) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (S2 : Znth 2 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 2) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (S3 : Znth 3 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 3) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (SW0 : Znth 0 (sublist (2 * (output_pixels_pre - output_pixels)) (2 * output_pixels_pre) W) fz = Znth (2 * (output_pixels_pre - output_pixels)) W fz) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (SW1 : Znth 1 (sublist (2 * (output_pixels_pre - output_pixels)) (2 * output_pixels_pre) W) fz = Znth (2 * (output_pixels_pre - output_pixels) + 1) W fz) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (Hah : Znth (2 * (output_pixels_pre - output_pixels)) W __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels)) W fz) by (apply Znth_indep; lia).
assert (Hav : Znth (2 * (output_pixels_pre - output_pixels) + 1) W __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels) + 1) W fz) by (apply Znth_indep; lia).
pose proof (ib_run_len T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) output_pixels_pre (output_pixels_pre - output_pixels) HGeom Hk0 Hk1) as Hrl.
assert (Hknn : 0 <= (output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4)) by (apply Z.mul_nonneg_nonneg; lia).
assert (Hmono : (output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) <= (output_pixels_pre - 1) * (channels_pre ÷ 4 + output_increment_pre ÷ 4)) by (apply Z.mul_le_mono_nonneg_r; lia).
assert (Hout : output = output_pre + ((output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) + 0) * 4).
{ unfold wrap64 in PreH7. rewrite PreH7. unfold unsigned_last_nbits. rewrite Z.mod_small by (change (2 ^ 64) with 18446744073709551616; lia). lia. }
entailer_with ltac:(lia).
1: (apply sub_step1; lia).
1: (apply sub_step2; lia).
1: (apply sub_step1; lia).
1: (apply sub_step2; lia).
1: (rewrite sse_alpha_h, SW0, Hah; reflexivity).
1: (rewrite sse_alpha_v, SW1, Hav; reflexivity).
1: (replace ((channels_pre - channels_pre) ÷ 4) with 0 by (rewrite Z.sub_diag; reflexivity); rewrite ib_state_0 by (split; lia); reflexivity).
1: (rewrite S0; unfold ib_addr; rewrite Z.sub_diag, ?Z.add_0_r; reflexivity).
1: (rewrite S1; unfold ib_addr; rewrite Z.sub_diag, ?Z.add_0_r; reflexivity).
1: (rewrite S2; unfold ib_addr; rewrite Z.sub_diag, ?Z.add_0_r; reflexivity).
1: (rewrite S3; unfold ib_addr; rewrite Z.sub_diag, ?Z.add_0_r; reflexivity).
1: (replace ((channels_pre - channels_pre) ÷ 4) with 0 by (rewrite Z.sub_diag; reflexivity); lia).

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_3_pure : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_3_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_3_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_17_pure : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_17_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_17_pure; intros; 
right. intros.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
name_hyps Out.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
match goal with H : i0 = ib_addr ?T ?off ?q + (channels_pre - ?c) |- _ =>
  pose proof (HRows q ltac:(lia)) as (Ra & Rb & Rc);
  set (A := ib_addr T off q) in *;
  assert (Hnc : channels_pre = 4 * (channels_pre ÷ 4)) by (qr_facts; lia);
  assert (Hc4 : c = 4 * (c ÷ 4)) by (qr_facts; lia);
  assert (Hd : A - fb = 4 * ((A - fb) / 4)) by (pose proof (Z.div_mod (A - fb) 4 ltac:(lia)); lia);
  assert (Hi : i0 - fb = 4 * ((A - fb) / 4 + channels_pre ÷ 4 - c ÷ 4 + 0)) by lia;
  entailer_with ltac:(lia)
end.
all: first [ (rewrite Hi, Z.mul_comm; apply Z.rem_mul; lia) | (rewrite Hi, Z.mul_comm, Z.quot_mul by lia; lia) ].

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_25 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_25.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_25; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_41 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_41.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_41; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_51 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_51.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_51; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_62 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_62.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_62; intros _; unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_62_aux; intros; 
struct_prep.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
name_hyps Out.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
match goal with H : i2 = ib_addr ?T ?off ?q + (channels_pre - ?c) |- _ =>
  pose proof (HRows q ltac:(lia)) as (Ra & Rb & Rc);
  set (A := ib_addr T off q) in *;
  assert (Hnc : channels_pre = 4 * (channels_pre ÷ 4)) by (qr_facts; lia);
  assert (Hc4 : c = 4 * (c ÷ 4)) by (qr_facts; lia);
  assert (Hd : A - fb = 4 * ((A - fb) / 4)) by (pose proof (Z.div_mod (A - fb) 4 ltac:(lia)); lia);
  assert (Hi : i2 - fb = 4 * ((A - fb) / 4 + channels_pre ÷ 4 - c ÷ 4 + 0)) by lia;
  entailer_with ltac:(lia)
end.
all: first [ (rewrite Hi, Z.mul_comm; apply Z.rem_mul; lia) | (rewrite Hi, Z.mul_comm, Z.quot_mul by lia; lia) ].

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_76 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_76.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_76; intros; 
match goal with
| |- context[UIntArray.undef_full ?p ?n] =>
    match goal with |- context[UIntArray.full p n ?l] => sep_apply (UIntArray.full_to_undef_full p n l) end
end.
repeat (match goal with |- _ |-- “ ?P ” && _ => refine (coq_prop_andp_right P _ _ _ _); [ | first [ assumption | lia ] ] end).
sepcon_assoc_change.
sepcon_cancel.

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_90 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_90.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_90; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_106 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_106.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_106; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_118_pure : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_118_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_118_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_133 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_133.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_133; intros; aux_tac. Qed.
