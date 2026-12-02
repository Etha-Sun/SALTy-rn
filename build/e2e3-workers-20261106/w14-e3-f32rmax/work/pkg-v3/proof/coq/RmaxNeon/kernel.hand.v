Ltac kred2 := kred; try (change (Z.of_N 0) with 0 in *); try (change (Z.of_N (Pos.Ndouble 1)) with 2 in *).

Ltac kcontra := try (exfalso; match goal with H : ?a <> ?a |- _ => exact (H eq_refl) | H : ?a = ?b |- _ => discriminate H end).

Ltac ksubret := repeat match goal with H : ?v = pack32 _ _ |- _ => is_var v; subst v end.

Ltac kznth := repeat match goal with |- context[Znth ?i (bitsl ?L) 0] => rewrite (Znth_bitsl L i ltac:(lia)) end.

Ltac klp := repeat first [ rewrite (lane32_pack32_0 (bits32 _) (bits32 _) (bits32_range _) (bits32_range _)) | rewrite (lane32_pack32_1 (bits32 _) (bits32 _) (bits32_range _) (bits32_range _)) ].

Ltac ktail :=
  match goal with
  | Hb : bits32 ?r = lane32 ?w 0 |- context[of32 ?t] =>
      let E := fresh "E" in
      assert (E : r = of32 t);
      [ rewrite <- (of32_bits32 r); f_equal; rewrite Hb; ksubret;
        cbv [tail_red tl_d tl_c tl_b tl_a Z.land Pos.land Z.eqb Pos.eqb Z.of_N Pos.Ndouble Pos.Nsucc_double]; kznth; klp; reflexivity
      | rewrite E; entailer! ]
  end.

Lemma vgen_ext4 : forall {A : Type} (f g : Z -> A), (forall j, 0 <= j < 4 -> f j = g j) -> vgen 4 f = vgen 4 g.
Proof.
  intros A f g H. unfold vgen. apply map_ext_in. intros a Ha.
  apply in_map_iff in Ha as [k [Hk Hin]]. apply in_seq in Hin. subst a. apply H. cbn in Hin. lia.
Qed.

Lemma kok_X : forall X n m, Zlength X = n -> m <= n -> no_nan_list X n -> forall i, 0 <= i < m -> ok (Znth i (bitsl X) 0).
Proof.
  intros X n m HL Hm H i Hi. split; [apply bitsl_range; lia | apply (no_nan_list_nnl X n); [lia | exact H | lia]].
Qed.

Lemma kok_init : forall Init, no_nan Init -> ok (bits32 Init).
Proof. intros Init H. split; [apply bits32_range | exact H]. Qed.

Lemma kstep : forall (X : list fp32) Init n pos m off V, Zlength X = n -> 0 < m -> 0 <= off -> off + 4 <= m -> pos + m <= n ->
  no_nan_list X n -> no_nan Init -> lane_inv4 (bits32 Init) (bitsl X) pos m off V ->
  lane_inv4 (bits32 Init) (bitsl X) (pos + m) m off
    (vgen 4 (fun j => neon_fmax (Znth j V 0) (bits32 (Znth (pos + off + j) X fz)))).
Proof.
  intros X Init n pos m off V HL Hm Ho Hom Hl HX HI HV.
  pose proof HV as [_ [Hp _]].
  assert (E : vgen 4 (fun j => neon_fmax (Znth j V 0) (bits32 (Znth (pos + off + j) X fz))) =
              vgen 4 (fun j => neon_fmax (Znth j V 0) (Znth (pos + off + j) (bitsl X) 0))).
  { apply vgen_ext4. intros j Hj. rewrite Znth_bitsl by lia. reflexivity. }
  rewrite E. apply (lane_step m (bits32 Init) (bitsl X) pos off V Hm Ho Hom (kok_X X n (pos + m) HL Hl HX) (kok_init _ HI) HV).
Qed.

Lemma kremN : forall a N, 0 < N -> 0 <= a -> Z.rem a N = 0 -> a = N * (a / N).
Proof. intros a N HN Ha H. rewrite Z.rem_mod_nonneg in H by lia. pose proof (Z.div_mod a N ltac:(lia)). lia. Qed.

Lemma krem_intro : forall a N k, 0 < N -> 0 <= a -> a = N * k -> Z.rem a N = 0.
Proof. intros a N k HN Ha E. rewrite Z.rem_mod_nonneg by lia. rewrite E, Z.mul_comm. apply Z.mod_mul. lia. Qed.

Ltac krem1 := match goal with
  | H : Z.rem ?a 64 = 0 |- _ => pose proof (kremN a 64 ltac:(lia) ltac:(lia) H) as Hq64; clear H
  | H : Z.rem ?a 16 = 0 |- _ => pose proof (kremN a 16 ltac:(lia) ltac:(lia) H) as Hq16; clear H
  end.

Lemma proof_of_xnn_max_f32_return_wit_1 : xnn_max_f32_return_wit_1.
Proof. unfold xnn_max_f32_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_xnn_loadu_f32_return_wit_1 : xnn_loadu_f32_return_wit_1.
Proof. unfold xnn_loadu_f32_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_xnn_set1_f32_return_wit_1 : xnn_set1_f32_return_wit_1.
Proof. unfold xnn_set1_f32_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_return_wit_1 : load_tail_reduce_minmax_f32_return_wit_1.
Proof. unfold load_tail_reduce_minmax_f32_return_wit_1; left; intros; kland; kred2; kcontra; ktail. Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_return_wit_2 : load_tail_reduce_minmax_f32_return_wit_2.
Proof. unfold load_tail_reduce_minmax_f32_return_wit_2; left; intros; kland; kred2; kcontra; ktail. Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_return_wit_3 : load_tail_reduce_minmax_f32_return_wit_3.
Proof. unfold load_tail_reduce_minmax_f32_return_wit_3; left; intros; kland; kred2; kcontra; ktail. Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_return_wit_4 : load_tail_reduce_minmax_f32_return_wit_4.
Proof. unfold load_tail_reduce_minmax_f32_return_wit_4; left; intros; kland; kred2; kcontra; ktail. Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_1 : xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_1.
Proof.
  unfold xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_1; left; intros.
  Exists (vgen 4 (fun _ => bits32 Init)) (vgen 4 (fun _ => bits32 Init)) (vgen 4 (fun _ => bits32 Init)) (vgen 4 (fun _ => bits32 Init)).
  repeat rewrite Znth_vgen by lia. cbv beta.
  repeat rewrite sizeof_float in *.
  entailer!.
  all: try (rewrite Z.sub_diag; change (Z.shiftr 0 2) with 0).
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
  all: try (apply lane_init_gen; [lia | apply Zlength_vgen; lia | intros j Hj; rewrite Znth_vgen by lia; reflexivity]).
  all: try reflexivity.
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_2 : xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_2.
Proof.
  unfold xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_2; left; intros.
  repeat rewrite sizeof_float in *.
  repeat krem1.
  assert (Ep : Z.shiftr (batch_pre - (batch - 16 * 4)) 2 = Z.shiftr (batch_pre - batch) 2 + 16) by (ksh; kdiv; lia).
  assert (Hp : 0 <= Z.shiftr (batch_pre - batch) 2) by (ksh; kdiv; lia).
  assert (Hb : Z.shiftr (batch_pre - batch) 2 + 16 <= Z.shiftr batch_pre 2) by (ksh; kdiv; lia).
  repeat rewrite Ep.
  remember (Z.shiftr (batch_pre - batch) 2) as pos eqn:Epos.
  Exists (vgen 4 (fun j => neon_fmax (Znth j V3_2 0) (bits32 (Znth (pos + 12 + j) X fz))))
         (vgen 4 (fun j => neon_fmax (Znth j V2_2 0) (bits32 (Znth (pos + 8 + j) X fz))))
         (vgen 4 (fun j => neon_fmax (Znth j V1_2 0) (bits32 (Znth (pos + 4 + j) X fz))))
         (vgen 4 (fun j => neon_fmax (Znth j V0_2 0) (bits32 (Znth (pos + 0 + j) X fz)))).
  repeat rewrite Znth_vgen by lia. cbv beta.
  entailer!.
  all: try (eapply (kstep X Init (Z.shiftr batch_pre 2)); [exact PreH13 | lia | lia | lia | lia | exact PreH12 | exact PreH11 | eassumption]).
  all: try (apply (krem_intro _ 64 ((batch_pre - batch) / 64 + 1)); lia).
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_3 : xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_3.
Proof.
unfold xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_3; left; intros.
  repeat rewrite sizeof_float in *.
  repeat krem1.
  assert (Hr : Z.rem (batch_pre - batch) 16 = 0) by (apply (krem_intro _ 16 (4 * ((batch_pre - batch) / 64))); lia).
  assert (Hp : Z.shiftr (batch_pre - batch) 2 <= Z.shiftr batch_pre 2) by (ksh; kdiv; lia).
  Exists V3 (vgen 4 (fun j => neon_fmax (Znth j V2 0) (Znth j V3 0))) V1
         (vgen 4 (fun j => neon_fmax (neon_fmax (Znth j V0 0) (Znth j V1 0)) (neon_fmax (Znth j V2 0) (Znth j V3 0)))).
  repeat rewrite Znth_vgen by lia. cbv beta.
  entailer!.
  all: try (apply (lane_merge4 _ _ _ _ _ _ _ PreH7 PreH8 PreH9 PreH10 (kok_init _ PreH11) (kok_X X (Z.shiftr batch_pre 2) _ PreH13 Hp PreH12))).
  all: try (apply (krem_intro _ 64 ((batch_pre - batch) / 64)); lia).
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_4 : xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_4.
Proof.
unfold xnn_f32_rmax_ukernel__neon_u16_acc4_entail_wit_4; left; intros.
  repeat rewrite sizeof_float in *.
  repeat krem1.
  assert (Ep : Z.shiftr (batch_pre - (batch_2 - 4 * 4)) 2 = Z.shiftr (batch_pre - batch_2) 2 + 4) by (ksh; kdiv; lia).
  assert (Hp : 0 <= Z.shiftr (batch_pre - batch_2) 2) by (ksh; kdiv; lia).
  assert (Hb : Z.shiftr (batch_pre - batch_2) 2 + 4 <= Z.shiftr batch_pre 2) by (ksh; kdiv; lia).
  repeat rewrite Ep.
  remember (Z.shiftr (batch_pre - batch_2) 2) as pos eqn:Epos.
  Exists V3_3 V2_3 V1_3
         (vgen 4 (fun j => neon_fmax (Znth j V0_3 0) (bits32 (Znth (pos + 0 + j) X fz)))).
  repeat rewrite Znth_vgen by lia. cbv beta.
  entailer!.
  all: try (match goal with |- _ |-- _ => repeat rewrite Z.add_0_r; entailer! end).
  all: try (eapply (kstep X Init (Z.shiftr batch_pre 2)); [exact PreH10 | lia | lia | lia | lia | exact PreH9 | exact PreH8 | eassumption]).
  all: try (apply (krem_intro _ 16 ((batch_pre - batch_2) / 16 + 1)); lia).
  all: try (apply (krem_intro _ 64 ((batch_pre - batch) / 64)); lia).
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__neon_u16_acc4_return_wit_1 : xnn_f32_rmax_ukernel__neon_u16_acc4_return_wit_1.
Proof.
unfold xnn_f32_rmax_ukernel__neon_u16_acc4_return_wit_1; left; intros.
  repeat rewrite sizeof_float in *.
  repeat krem1.
  assert (Hs : Z.shiftr (batch_pre - batch_2) 2 + Z.shiftr batch_2 2 = Z.shiftr batch_pre 2) by (ksh; kdiv; lia).
  assert (Hc : 0 <= Z.shiftr batch_2 2 < 4) by (ksh; kdiv; lia).
  assert (Hp : 0 <= Z.shiftr (batch_pre - batch_2) 2) by (ksh; kdiv; lia).
  pose proof (tail_final (bits32 Init) (bitsl X) (Z.shiftr (batch_pre - batch_2) 2) (Z.shiftr batch_2 2) V0_2 PreH7 (kok_init _ PreH8) Hc) as Ht.
  rewrite Hs in Ht.
  rewrite Zlength_bitsl in Ht.
  assert (Hl : Z.shiftr batch_pre 2 <= Zlength X) by lia.
  assert (HA : forall i, 0 <= i < Z.shiftr batch_pre 2 -> ok (Znth i (bitsl X) 0)) by (intros i Hi; exact (kok_X X (Z.shiftr batch_pre 2) _ PreH10 (Z.le_refl _) PreH9 i Hi)).
  rewrite (Ht Hl HA).
  unfold rmax_values.
  rewrite Z.mul_0_l, Z.add_0_r.
  entailer!.
Qed.
