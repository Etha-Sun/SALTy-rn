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

Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_1 : xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_1.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_1; intros; 
right. intros.
name_hyps Out. name_out output. name_alpha valphah valphav.
rewrite sizeof_float in *.
unfold two62, two64 in *.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
assert (Hk0 : 0 <= output_pixels_pre - output_pixels) by lia.
assert (Hk1 : output_pixels_pre - output_pixels < output_pixels_pre) by lia.
pose proof (HRows (4 * (output_pixels_pre - output_pixels)) ltac:(lia)) as (R0a & R0b & R0c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels) + 1) ltac:(lia)) as (R1a & R1b & R1c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels) + 2) ltac:(lia)) as (R2a & R2b & R2c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels) + 3) ltac:(lia)) as (R3a & R3b & R3c).
pose proof (ib_run_len T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) output_pixels_pre (output_pixels_pre - output_pixels) HGeom Hk0 Hk1) as Hrl.
assert (H0 : Z.quot (i0 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels)) + (channels_pre ÷ 4 - c)) by (apply quot_row; lia).
assert (H1 : Z.quot (i1 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels) + 1) + (channels_pre ÷ 4 - c)) by (apply quot_row; lia).
assert (H2 : Z.quot (i2 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels) + 2) + (channels_pre ÷ 4 - c)) by (apply quot_row; lia).
assert (H3 : Z.quot (i3 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels) + 3) + (channels_pre ÷ 4 - c)) by (apply quot_row; lia).
assert (Hah : valphah = Znth (2 * (output_pixels_pre - output_pixels)) W fz) by (unfold fp32_is in HAh; rewrite HAh; apply Znth_indep; lia).
assert (Hav : valphav = Znth (2 * (output_pixels_pre - output_pixels) + 1) W fz) by (unfold fp32_is in HAv; rewrite HAv; apply Znth_indep; lia).
pose proof (ib_step_eq T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) (output_pixels_pre - output_pixels) (channels_pre ÷ 4 - c) retval_2 i0 i1 i2 i3 valphah valphav T_15 T_16 T_17 T_18 T_19 T_20 T_21 T_22 T_23 T_24 T_25 T_26 T_27 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrl H0 H1 H2 H3 Hah Hav) as E.
entailer_with ltac:(lia).
assert (Hpos : (output - output_pre) ÷ 4 = (output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) + (channels_pre ÷ 4 - c)).
{ rewrite HOut. replace (output_pre + ((output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) + (channels_pre ÷ 4 - c)) * 4 - output_pre) with (((output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) + (channels_pre ÷ 4 - c)) * 4) by lia. rewrite Z.quot_mul by lia. reflexivity. }
rewrite Hpos.
replace (channels_pre ÷ 4 - (c - retval_2)) with (channels_pre ÷ 4 - c + retval_2) by lia.
exact E.

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_2 : xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_2.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_2; intros; 
right. intros.
name_hyps Out.
rewrite sizeof_float in *.
unfold two62, two64 in *.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
assert (Hsh : Z.shiftr channels_pre 2 = channels_pre ÷ 4) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; rewrite Z.quot_div_nonneg by lia; reflexivity).
rewrite Hsh in *.
replace (output_pixels_pre - output_pixels_pre) with 0 by lia.
pose proof (HRows (4 * 0) ltac:(lia)) as (R0a & R0b & R0c).
pose proof (HRows (4 * 0 + 1) ltac:(lia)) as (R1a & R1b & R1c).
pose proof (HRows (4 * 0 + 2) ltac:(lia)) as (R2a & R2b & R2c).
pose proof (HRows (4 * 0 + 3) ltac:(lia)) as (R3a & R3b & R3c).
pose proof (ib_run_len T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) output_pixels_pre 0 HGeom ltac:(lia) ltac:(lia)) as Hrl.
assert (H0 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth 0 T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * 0) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.mul_0_r, ?Z.add_0_l, ?Z.add_0_r; reflexivity ]).
assert (H1 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth 1 T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * 0 + 1) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.mul_0_r, ?Z.add_0_l, ?Z.add_0_r; reflexivity ]).
assert (H2 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth 2 T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * 0 + 2) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.mul_0_r, ?Z.add_0_l, ?Z.add_0_r; reflexivity ]).
assert (H3 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth 3 T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * 0 + 3) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.mul_0_r, ?Z.add_0_l, ?Z.add_0_r; reflexivity ]).
assert (Hah : Znth 0 W __default_fp32 = Znth (2 * 0) W fz) by (apply Znth_indep; lia).
assert (Hav : Znth 1 W __default_fp32 = Znth (2 * 0 + 1) W fz) by (apply Znth_indep; lia).
pose proof (ib_step_eq T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) 0 0 retval
  (unsigned_last_nbits (unsigned_last_nbits (Znth 0 T 0) 64 + input_offset_pre) 64)
  (unsigned_last_nbits (unsigned_last_nbits (Znth 1 T 0) 64 + input_offset_pre) 64)
  (unsigned_last_nbits (unsigned_last_nbits (Znth 2 T 0) 64 + input_offset_pre) 64)
  (unsigned_last_nbits (unsigned_last_nbits (Znth 3 T 0) 64 + input_offset_pre) 64)
  (Znth 0 W __default_fp32) (Znth 1 W __default_fp32) T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12 T_13 T_14
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrl H0 H1 H2 H3 Hah Hav) as E.
rewrite (ib_state_00 T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4)) in E.
entailer_with ltac:(lia).
all: try solve [ f_equal; lia ].
all: try solve [ unfold ib_addr; rewrite ?Z.mul_0_r, ?Z.add_0_l; lia ].
all: try solve [ unfold fp32_is; reflexivity ].
assert (Hpos : (output_pre - output_pre) ÷ 4 = 0 * (channels_pre ÷ 4 + output_increment_pre ÷ 4) + 0) by (rewrite Z.sub_diag; rewrite Z.quot_0_l by lia; lia).
rewrite Hpos.
replace (channels_pre ÷ 4 - (channels_pre ÷ 4 - retval)) with (0 + retval) by lia.
exact E.

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_3 : xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_3.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_3; intros; 
right. intros.
name_hyps Out. name_out output.
rewrite sizeof_float in *.
unfold two62, two64 in *.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
assert (Hsh : Z.shiftr channels_pre 2 = channels_pre ÷ 4) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; rewrite Z.quot_div_nonneg by lia; reflexivity).
rewrite Hsh in *.
assert (Hk0 : 0 <= output_pixels_pre - output_pixels) by lia.
assert (Hk1 : output_pixels_pre - output_pixels < output_pixels_pre) by lia.
pose proof (HRows (4 * (output_pixels_pre - output_pixels)) ltac:(lia)) as (R0a & R0b & R0c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels) + 1) ltac:(lia)) as (R1a & R1b & R1c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels) + 2) ltac:(lia)) as (R2a & R2b & R2c).
pose proof (HRows (4 * (output_pixels_pre - output_pixels) + 3) ltac:(lia)) as (R3a & R3b & R3c).
pose proof (ib_run_len T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) output_pixels_pre (output_pixels_pre - output_pixels) HGeom Hk0 Hk1) as Hrl.
assert (S0 : Znth 0 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 0) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (S1 : Znth 1 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 1) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (S2 : Znth 2 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 2) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (S3 : Znth 3 (sublist (4 * (output_pixels_pre - output_pixels)) (4 * output_pixels_pre) T) 0 = Znth (4 * (output_pixels_pre - output_pixels) + 3) T 0) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (SW0 : Znth 0 (sublist (2 * (output_pixels_pre - output_pixels)) (2 * output_pixels_pre) W) __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels)) W __default_fp32) by (rewrite Znth_sublist by lia; f_equal; lia).
assert (SW1 : Znth 1 (sublist (2 * (output_pixels_pre - output_pixels)) (2 * output_pixels_pre) W) __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels) + 1) W __default_fp32) by (rewrite Znth_sublist by lia; f_equal; lia).
rewrite ?S0, ?S1, ?S2, ?S3, ?SW0, ?SW1.
assert (H0 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 0) T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels)) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.add_0_r; reflexivity ]).
assert (H1 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 1) T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels) + 1) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.add_0_r; reflexivity ]).
assert (H2 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 2) T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels) + 2) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.add_0_r; reflexivity ]).
assert (H3 : Z.quot (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 3) T 0) 64 + input_offset_pre) 64 - fb) 4 = ib_row T input_offset_pre fb (4 * (output_pixels_pre - output_pixels) + 3) + 0) by (unfold ib_row; apply quot_row; [ lia | lia | unfold ib_addr; rewrite ?Z.add_0_r; reflexivity ]).
assert (Hah : Znth (2 * (output_pixels_pre - output_pixels)) W __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels)) W fz) by (apply Znth_indep; lia).
assert (Hav : Znth (2 * (output_pixels_pre - output_pixels) + 1) W __default_fp32 = Znth (2 * (output_pixels_pre - output_pixels) + 1) W fz) by (apply Znth_indep; lia).
pose proof (ib_step_eq T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) (output_pixels_pre - output_pixels) 0 retval_2
  (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 0) T 0) 64 + input_offset_pre) 64)
  (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 1) T 0) 64 + input_offset_pre) 64)
  (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 2) T 0) 64 + input_offset_pre) 64)
  (unsigned_last_nbits (unsigned_last_nbits (Znth (4 * (output_pixels_pre - output_pixels) + 3) T 0) 64 + input_offset_pre) 64)
  (Znth (2 * (output_pixels_pre - output_pixels)) W __default_fp32) (Znth (2 * (output_pixels_pre - output_pixels) + 1) W __default_fp32)
  T_15 T_16 T_17 T_18 T_19 T_20 T_21 T_22 T_23 T_24 T_25 T_26 T_27
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrl H0 H1 H2 H3 Hah Hav) as E.
assert (Hknn : 0 <= (output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4)) by (apply Z.mul_nonneg_nonneg; lia).
rewrite (ib_state_0 T F W Out input_offset_pre fb (channels_pre ÷ 4) (output_increment_pre ÷ 4) (output_pixels_pre - output_pixels)) in E by (split; lia).
assert (Hmono : (output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) <= (output_pixels_pre - 1) * (channels_pre ÷ 4 + output_increment_pre ÷ 4)) by (apply Z.mul_le_mono_nonneg_r; lia).
assert (Hout : output = output_pre + 4 * ((output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4))).
{ unfold wrap64 in HOut. rewrite HOut. apply unsigned_last_nbits_eq. split; lia. }
entailer_with ltac:(lia).
all: try solve [ f_equal; lia ].
all: try solve [ unfold ib_addr; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.add_0_l; lia ].
all: try solve [ unfold fp32_is; reflexivity ].
all: try solve [ apply sub_step1; lia ].
all: try solve [ apply sub_step2; lia ].
assert (Hpos : (output - output_pre) ÷ 4 = (output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4) + 0).
{ rewrite Hout. replace (output_pre + 4 * ((output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4)) - output_pre) with (((output_pixels_pre - output_pixels) * (channels_pre ÷ 4 + output_increment_pre ÷ 4)) * 4) by lia. rewrite Z.quot_mul by lia. lia. }
rewrite Hpos.
replace (channels_pre ÷ 4 - (channels_pre ÷ 4 - retval_2)) with (0 + retval_2) by lia.
exact E.

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_4 : xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_4.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_entail_wit_4; intros; 
right. intros.
name_hyps Out. name_out output.
rewrite sizeof_float in *.
unfold two62, two64 in *.
pose proof (ib_geom_facts _ _ _ _ HGeom) as (Hn & Hinc & HP & Hbound & Hnt & Hmul).
pose proof (Z.quot_rem output_increment_pre 4 ltac:(lia)) as Hi4.
entailer_with ltac:(lia).
all: try solve [ replace (output_pixels_pre - (output_pixels - 1)) with ((output_pixels_pre - output_pixels) + 1) by lia; rewrite ib_run_succ by lia; replace (channels_pre ÷ 4 - 0) with (channels_pre ÷ 4) by lia; reflexivity ].
all: try solve [ unfold wrap64; rewrite wrap_add_l; f_equal; rewrite HOut; lia ].

Qed.
Lemma proof_of_xnn_f32_ibilinear_ukernel__rvv_u4v_return_wit_1 : xnn_f32_ibilinear_ukernel__rvv_u4v_return_wit_1.
Proof. unfold xnn_f32_ibilinear_ukernel__rvv_u4v_return_wit_1; intros; 
right. intros.
rewrite sizeof_float in *.
subst output_pixels_2.
rewrite (Zsublist_nil T (4 * (output_pixels_pre - 0)) (4 * output_pixels_pre)) by lia.
rewrite (Zsublist_nil W (2 * (output_pixels_pre - 0)) (2 * output_pixels_pre)) by lia.
rewrite PtrArray.full_empty, FloatArray.full_empty.
entailer_with ltac:(lia).
all: try solve [ replace (output_pixels_pre - 0) with output_pixels_pre by lia; reflexivity ].
all: try solve [ replace (4 * (output_pixels_pre - 0)) with (4 * output_pixels_pre) by lia; apply sublist_self; lia ].
all: try solve [ replace (2 * (output_pixels_pre - 0)) with (2 * output_pixels_pre) by lia; apply sublist_self; lia ].

Qed.
