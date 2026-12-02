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

Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_9 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_9.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_9; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_25 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_25.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_25; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_41 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_41.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_41; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_57 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_57.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_57; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_73 : xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_73.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_safety_wit_73; intros; safety_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_entail_wit_6_1 : xnn_f32_ibilinear_ukernel__sse_u8_entail_wit_6_1.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_entail_wit_6_1; intros; 
right. intros.
name_hyps Out. name_out output_2.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
assert (Hc : c_2 = 12).
{ assert (Hcs : c_2 = 4 \/ c_2 = 8 \/ c_2 = 12) by (qr_facts; lia).
  destruct Hcs as [Hc | [Hc | Hc]]; rewrite Hc in PreH48, PreH49;
  first [ exact Hc | (exfalso; vm_compute in PreH48, PreH49; first [ apply PreH48; reflexivity | apply PreH49; reflexivity | discriminate PreH48 | discriminate PreH49 ]) ]. }
subst c_2.
assert (Hnc : channels_pre = 4 * (channels_pre ÷ 4)) by (qr_facts; lia).
assert (Hic : output_increment_pre = 4 * (output_increment_pre ÷ 4)) by (qr_facts; lia).
assert (HDe : (channels_pre - 12) ÷ 4 = channels_pre ÷ 4 - 3) by (qr_facts; lia).
rewrite HDe in *.
assert (Hk0 : 0 <= (output_pixels_pre - output_pixels_2)) by lia.
assert (Hk1 : (output_pixels_pre - output_pixels_2) < output_pixels_pre) by lia.
assert (Hq4 : forall a b, a = b * 4 -> a ÷ 4 = b) by (intros a b Hab; subst a; apply Z.quot_mul; lia).
pose proof (HRows (4 * (output_pixels_pre - output_pixels_2)) ltac:(lia)) as (R0a & R0b & R0c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels_2) + 1) ltac:(lia)) as (R1a & R1b & R1c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels_2) + 2) ltac:(lia)) as (R2a & R2b & R2c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels_2) + 3) ltac:(lia)) as (R3a & R3b & R3c).
pose proof (ib_run_len T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) output_pixels_pre (output_pixels_pre - output_pixels_2) HGeom Hk0 Hk1) as Hrl.
assert (Hah : Znth (2 * (output_pixels_pre - output_pixels_2)) W __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels_2)) W fz) by (apply Znth_indep; lia).
assert (Hav : Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W fz) by (apply Znth_indep; lia).
assert (Hprod : (output_pixels_pre - (output_pixels_2 - 1)) * ((channels_pre ÷ 4) + (output_increment_pre ÷ 4)) = (output_pixels_pre - output_pixels_2) * ((channels_pre ÷ 4) + (output_increment_pre ÷ 4)) + ((channels_pre ÷ 4) + (output_increment_pre ÷ 4))) by ring.
assert (Hptr : output_2 = output_pre + ((output_pixels_pre - output_pixels_2) * ((channels_pre ÷ 4) + (output_increment_pre ÷ 4)) + ((channels_pre ÷ 4) - 3)) * 4) by (rewrite HOut; reflexivity).
assert (Hpos1 : ((output_2 - output_pre) ÷ 4) = (output_pixels_pre - output_pixels_2) * ((channels_pre ÷ 4) + (output_increment_pre ÷ 4)) + ((channels_pre ÷ 4) - 3)) by (apply Hq4; lia).
assert (HH1_0 : ((i0_2 - fb) ÷ 4) = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2)) + ((channels_pre ÷ 4) - 3)) by (apply quot_row; lia).
assert (HH1_1 : ((i1_2 - fb) ÷ 4) = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2) + 1) + ((channels_pre ÷ 4) - 3)) by (apply quot_row; lia).
assert (HH1_2 : ((i2_2 - fb) ÷ 4) = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2) + 2) + ((channels_pre ÷ 4) - 3)) by (apply quot_row; lia).
assert (HH1_3 : ((i3_2 - fb) ÷ 4) = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2) + 3) + ((channels_pre ÷ 4) - 3)) by (apply quot_row; lia).
pose proof (sse_step T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) (output_pixels_pre - output_pixels_2) ((channels_pre ÷ 4) - 3) 2 ((output_2 - output_pre) ÷ 4) ((i0_2 - fb) ÷ 4) ((i1_2 - fb) ÷ 4) ((i2_2 - fb) ÷ 4) ((i3_2 - fb) ÷ 4) (Znth (2 * (output_pixels_pre - output_pixels_2)) W __default_fp32) (Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W __default_fp32) (sse_storel_vals (sse_ibvec F ((i0_2 - fb) ÷ 4) ((i1_2 - fb) ÷ 4) ((i2_2 - fb) ÷ 4) ((i3_2 - fb) ÷ 4) (Znth (2 * (output_pixels_pre - output_pixels_2)) W __default_fp32) (Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W __default_fp32)))
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrl Hpos1 HH1_0 HH1_1 HH1_2 HH1_3 Hah Hav (sse_storel_ibvec _ _ _ _ _ _ _)) as E1.
assert (Hpos2 : ((output_2 + 2 * 4 - output_pre) ÷ 4) = (output_pixels_pre - output_pixels_2) * ((channels_pre ÷ 4) + (output_increment_pre ÷ 4)) + ((channels_pre ÷ 4) - 3 + 2)) by (apply Hq4; lia).
assert (HH2_0 : ((i0_2 - fb) ÷ 4) + 2 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2)) + ((channels_pre ÷ 4) - 3 + 2)) by (lia).
assert (HH2_1 : ((i1_2 - fb) ÷ 4) + 2 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2) + 1) + ((channels_pre ÷ 4) - 3 + 2)) by (lia).
assert (HH2_2 : ((i2_2 - fb) ÷ 4) + 2 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2) + 2) + ((channels_pre ÷ 4) - 3 + 2)) by (lia).
assert (HH2_3 : ((i3_2 - fb) ÷ 4) + 2 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels_2) + 3) + ((channels_pre ÷ 4) - 3 + 2)) by (lia).
pose proof (sse_step T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) (output_pixels_pre - output_pixels_2) ((channels_pre ÷ 4) - 3 + 2) 1 ((output_2 + 2 * 4 - output_pre) ÷ 4) (((i0_2 - fb) ÷ 4) + 2) (((i1_2 - fb) ÷ 4) + 2) (((i2_2 - fb) ÷ 4) + 2) (((i3_2 - fb) ÷ 4) + 2) (Znth (2 * (output_pixels_pre - output_pixels_2)) W __default_fp32) (Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W __default_fp32) (sse_store_ss_vals (sse_movehl_lanes (sse_ibvec F ((i0_2 - fb) ÷ 4) ((i1_2 - fb) ÷ 4) ((i2_2 - fb) ÷ 4) ((i3_2 - fb) ÷ 4) (Znth (2 * (output_pixels_pre - output_pixels_2)) W __default_fp32) (Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W __default_fp32)) (sse_ibvec F ((i0_2 - fb) ÷ 4) ((i1_2 - fb) ÷ 4) ((i2_2 - fb) ÷ 4) ((i3_2 - fb) ÷ 4) (Znth (2 * (output_pixels_pre - output_pixels_2)) W __default_fp32) (Znth (2 * (output_pixels_pre - output_pixels_2) + 1) W __default_fp32))))
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrl Hpos2 HH2_0 HH2_1 HH2_2 HH2_3 Hah Hav (sse_store_ss_movehl_ibvec _ _ _ _ _ _ _)) as E2.
replace (output_pixels_pre - (output_pixels_2 - 1)) with ((output_pixels_pre - output_pixels_2) + 1) by lia.
rewrite ib_run_succ by lia.
entailer_with ltac:(lia).
1: (rewrite <- E1 in E2; replace ((channels_pre ÷ 4) - 3 + 2 + 1) with (channels_pre ÷ 4) in E2 by lia; exact E2).
1: (rewrite wrap_add_l; unfold wrap64; f_equal; lia).

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_4 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_4.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_4; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_18_pure : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_18_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_18_pure; intros; 
right. intros.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
name_hyps Out.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
match goal with H : i1 = ib_addr ?T ?off ?q + (channels_pre - ?c) |- _ =>
  pose proof (HRows q ltac:(lia)) as (Ra & Rb & Rc);
  set (A := ib_addr T off q) in *;
  assert (Hnc : channels_pre = 4 * (channels_pre ÷ 4)) by (qr_facts; lia);
  assert (Hc4 : c = 4 * (c ÷ 4)) by (qr_facts; lia);
  assert (Hd : A - fb = 4 * ((A - fb) / 4)) by (pose proof (Z.div_mod (A - fb) 4 ltac:(lia)); lia);
  assert (Hi : i1 - fb = 4 * ((A - fb) / 4 + channels_pre ÷ 4 - c ÷ 4 + 0)) by lia;
  entailer_with ltac:(lia)
end.
all: first [ (rewrite Hi, Z.mul_comm; apply Z.rem_mul; lia) | (rewrite Hi, Z.mul_comm, Z.quot_mul by lia; lia) ].

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_27 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_27.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_27; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_43_pure : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_43_pure.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_43_pure; intros; pure_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_53 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_53.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_53; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_63 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_63.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_63; intros _; unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_63_aux; intros; 
struct_prep.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
name_hyps Out.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
match goal with H : i3 = ib_addr ?T ?off ?q + (channels_pre - ?c) |- _ =>
  pose proof (HRows q ltac:(lia)) as (Ra & Rb & Rc);
  set (A := ib_addr T off q) in *;
  assert (Hnc : channels_pre = 4 * (channels_pre ÷ 4)) by (qr_facts; lia);
  assert (Hc4 : c = 4 * (c ÷ 4)) by (qr_facts; lia);
  assert (Hd : A - fb = 4 * ((A - fb) / 4)) by (pose proof (Z.div_mod (A - fb) 4 ltac:(lia)); lia);
  assert (Hi : i3 - fb = 4 * ((A - fb) / 4 + channels_pre ÷ 4 - c ÷ 4 + 0)) by lia;
  entailer_with ltac:(lia)
end.
all: first [ (rewrite Hi, Z.mul_comm; apply Z.rem_mul; lia) | (rewrite Hi, Z.mul_comm, Z.quot_mul by lia; lia) ].

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_77 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_77.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_77; intros _; unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_77_aux; intros; 
struct_prep.
rewrite ?sizeof_float in *.
unfold two62, two64 in *.
try (change (2 * 4) with 8 in *); try (change (1 * 4) with 4 in *).
name_hyps Out.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
match goal with H : output = output_pre + (?K * (?nn + ?ii) + (channels_pre - ?c) ÷ 4) * 4 |- _ =>
  assert (Hm0 : 0 <= K * (nn + ii)) by (apply Z.mul_nonneg_nonneg; lia);
  assert (Hm : K * (nn + ii) <= (output_pixels_pre - 1) * (nn + ii)) by (apply Z.mul_le_mono_nonneg_r; lia);
  assert (Hnc : channels_pre = 4 * (channels_pre ÷ 4)) by (qr_facts; lia);
  assert (Hc4 : c = 4 * (c ÷ 4)) by (qr_facts; lia);
  assert (Hq : (channels_pre - c) ÷ 4 = channels_pre ÷ 4 - c ÷ 4) by (qr_facts; lia);
  assert (Ho : output + 8 - output_pre = 4 * (K * (nn + ii) + (channels_pre ÷ 4 - c ÷ 4) + 2)) by (rewrite <- Hq; lia);
  try (match goal with Hh : Z.land c 8 <> 0 |- _ => pose proof (proj1 (land_tail c ltac:(lia) ltac:(lia) ltac:(first [assumption | (qr_facts; lia)])) Hh) as Hcge8 end);
  try (match goal with H4 : Z.land c 4 <> 0, H8 : Z.land c 8 <> 0 |- _ => pose proof (proj1 (proj2 (land_tail c ltac:(lia) ltac:(lia) ltac:(first [assumption | (qr_facts; lia)]))) H4 H8) as Hc12 end);
  entailer_with ltac:(lia)
end.
all: first [ solve [ try subst output; try subst i0; try subst i0_2; try subst i0_3; try subst i1; try subst i1_2; try subst i1_3; try subst i2; try subst i2_2; try subst i2_3; try subst i3; try subst i3_2; try subst i3_3; entailer_with ltac:(lia) ] | (rewrite Ho, Z.mul_comm; apply Z.rem_mul; lia) | (rewrite Ho, Z.mul_comm, Z.quot_mul by lia; lia) ].

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_92 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_92.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_92; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_108 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_108.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_108; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_119 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_119.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_119; intros; aux_tac. Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_135 : xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_135.
Proof. unfold xnn_f32_ibilinear_ukernel__sse_u8_partial_solve_wit_135; intros; aux_tac. Qed.
