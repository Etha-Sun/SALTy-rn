Lemma proof_of_xnn_max_f32_return_wit_1 : xnn_max_f32_return_wit_1.
Proof. unfold xnn_max_f32_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_xnn_loadu_f32_return_wit_1 : xnn_loadu_f32_return_wit_1.
Proof. unfold xnn_loadu_f32_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_xnn_set1_f32_return_wit_1 : xnn_set1_f32_return_wit_1.
Proof. unfold xnn_set1_f32_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_xnn_reduce_max_f32_return_wit_1 : xnn_reduce_max_f32_return_wit_1.
Proof.
  unfold xnn_reduce_max_f32_return_wit_1; left; intros.
  unfold avx_reduce_list. entailer!.
Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_entail_wit_1 : load_tail_reduce_minmax_f32_entail_wit_1.
Proof.
  unfold load_tail_reduce_minmax_f32_entail_wit_1; right; intros.
  repeat rewrite sizeof_float in *.
  repeat rewrite Z.sub_diag in *.
  repeat rewrite Z.add_0_r in *.
  repeat rewrite Z.sub_0_r in *.
  rewrite avx_tail_vec_0.
  subst input_pre.
  entailer!.
Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_entail_wit_2 : load_tail_reduce_minmax_f32_entail_wit_2.
Proof.
  unfold load_tail_reduce_minmax_f32_entail_wit_2; right; intros num_elements_pre input_pre V LL idx n base input kk_2 num_elements __default_fp32; intros.
  repeat rewrite sizeof_float in *.
  assert (Hk1 : num_elements_pre - (num_elements - 1) = kk_2 + 1) by lia.
  assert (Hk2 : num_elements_pre - num_elements = kk_2) by lia.
  rewrite Hk1, Hk2.
  assert (Hv : Znth 0 (sublist (idx + kk_2) n LL) __default_fp32 = Znth (idx + kk_2) LL fz).
  { rewrite (Znth_sublist __default_fp32 (idx + kk_2) 0 n LL) by lia.
    rewrite Z.add_0_l. apply Znth_indep. lia. }
  rewrite Hv.
  rewrite <- (avx_tail_vec_S V LL idx kk_2) by lia.
  assert (Hin : input = base + (idx + kk_2) * 4) by lia.
  replace (idx + (kk_2 + 1)) with ((idx + kk_2) + 1) by lia.
  replace (n - idx - (kk_2 + 1)) with (n - ((idx + kk_2) + 1)) by lia.
  replace (n - idx - kk_2) with (n - (idx + kk_2)) in * by lia.
  entailer!.
  apply (kfa_step base input (idx + kk_2) n LL); lia.
Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_return_wit_1 : load_tail_reduce_minmax_f32_return_wit_1.
Proof.
  unfold load_tail_reduce_minmax_f32_return_wit_1; left; intros num_elements_pre input_pre qcpp_vmax_pre max_pre V LL idx n base input kk num_elements retval PreH1; intros.
  repeat rewrite sizeof_float in *.
  assert (Hk : kk = num_elements_pre) by lia.
  assert (E : retval = of32 (avx_tail_red V LL idx num_elements_pre)).
  { rewrite <- (of32_bits32 retval). rewrite PreH1. unfold avx_tail_red. rewrite Hk. reflexivity. }
  rewrite Hk in PreH13; try rewrite Hk.
  rewrite E.
  replace (n - idx - num_elements_pre) with (n - (idx + num_elements_pre)) by lia.
  pose proof (kfa_join base input (idx + num_elements_pre) n LL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hj.
  sep_apply Hj.
  entailer!.
Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_7_pure : load_tail_reduce_minmax_f32_partial_solve_wit_7_pure.
Proof.
  unfold load_tail_reduce_minmax_f32_partial_solve_wit_7_pure.
  left; intros.
  entailer!; apply Zlength_avx_tail_vec; assumption.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1; left; intros.
  Exists (avx_set1_list Init) (avx_set1_list Init) (avx_set1_list Init) (avx_set1_list Init).
  repeat rewrite sizeof_float in *.
  rewrite Z.mul_0_l, Z.add_0_r.
  entailer!.
  all: try (rewrite Z.sub_diag; change (Z.shiftr 0 2) with 0).
  all: try (apply lane_init_gen; [lia | apply Zlength_avx_set1_list | intros j Hj; apply Znth_avx_set1_list; lia]).
  all: try reflexivity.
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2; left; intros.
  repeat rewrite sizeof_float in *.
  assert (Ep : Z.shiftr (batch_pre - (batch - 32 * 4)) 2 = Z.shiftr (batch_pre - batch) 2 + 32) by klia.
  assert (Hp : 0 <= Z.shiftr (batch_pre - batch) 2) by klia.
  assert (Hb : Z.shiftr (batch_pre - batch) 2 + 32 <= Z.shiftr batch_pre 2) by klia.
  assert (Hmod : Z.rem (batch_pre - (batch - 32 * 4)) 128 = 0) by klia.
  repeat rewrite Ep.
  remember (Z.shiftr (batch_pre - batch) 2) as pos eqn:Epos.
  Exists (avx_max256_list V3_2 (avx_loadu_ps_list X (pos + 24)))
         (avx_max256_list V2_2 (avx_loadu_ps_list X (pos + 16)))
         (avx_max256_list V1_2 (avx_loadu_ps_list X (pos + 8)))
         (avx_max256_list V0_2 (avx_loadu_ps_list X (pos + 0))).
  entailer!.
  all: try (eapply (kstep X Init (Z.shiftr batch_pre 2)); [eassumption | lia | lia | lia | lia | eassumption | eassumption | eassumption]).
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3; left; intros.
  repeat rewrite sizeof_float in *.
  assert (Hp : Z.shiftr (batch_pre - batch) 2 <= Z.shiftr batch_pre 2) by klia.
  assert (Hm32 : Z.rem (batch_pre - batch) 32 = 0) by klia.
  Exists V3 (avx_max256_list V2 V3) V1 (avx_max256_list (avx_max256_list V0 V1) (avx_max256_list V2 V3)).
  entailer!.
  all: try (apply (lane_merge _ _ _ _ _ _ _ PreH5 PreH6 PreH7 PreH8 (ok_init _ PreH11) (kok_X X (Z.shiftr batch_pre 2) _ PreH13 Hp PreH12))).
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4; left; intros.
  repeat rewrite sizeof_float in *.
  assert (Ep : Z.shiftr (batch_pre - (batch_2 - 8 * 4)) 2 = Z.shiftr (batch_pre - batch_2) 2 + 8) by klia.
  assert (Hp : 0 <= Z.shiftr (batch_pre - batch_2) 2) by klia.
  assert (Hb : Z.shiftr (batch_pre - batch_2) 2 + 8 <= Z.shiftr batch_pre 2) by klia.
  assert (Hmod : Z.rem (batch_pre - (batch_2 - 8 * 4)) 32 = 0) by klia.
  repeat rewrite Ep.
  remember (Z.shiftr (batch_pre - batch_2) 2) as pos eqn:Epos.
  Exists V3_3 V2_3 V1_3 (avx_max256_list V0_3 (avx_loadu_ps_list X (pos + 0))).
  entailer!.
  all: try (match goal with |- _ |-- _ => repeat rewrite Z.add_0_r; entailer! end).
  all: try (eapply (kstep X Init (Z.shiftr batch_pre 2)); [eassumption | lia | lia | lia | lia | eassumption | eassumption | eassumption]).
  all: try lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1 : xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1; left; intros.
  repeat rewrite sizeof_float in *.
  assert (Hs : Z.shiftr (batch_pre - batch_2) 2 + Z.shiftr batch_2 2 = Z.shiftr batch_pre 2) by klia.
  assert (Hc : 0 <= Z.shiftr batch_2 2) by klia.
  assert (Hp : 0 <= Z.shiftr (batch_pre - batch_2) 2) by klia.
  pose proof (tail_final (bits32 Init) X (Z.shiftr (batch_pre - batch_2) 2) (Z.shiftr batch_2 2) V0_2 PreH5 (ok_init _ PreH8) Hc) as Ht.
  rewrite Hs in Ht.
  assert (HA : forall i, 0 <= i < Z.shiftr batch_pre 2 -> ok (Znth i (bitsl X) 0)) by (intros i Hi; exact (kok_X X (Z.shiftr batch_pre 2) _ PreH10 (Z.le_refl _) PreH9 i Hi)).
  assert (Hq : fp32_eq (of32 (avx_tail_red V0_2 X (Z.shiftr (batch_pre - batch_2) 2) (Z.shiftr batch_2 2))) (rmax_values Init (Z.shiftr batch_pre 2) X)).
  { unfold avx_tail_red, rmax_values. apply Ht; [lia | exact HA]. }
  rewrite Z.mul_0_l, Z.add_0_r.
  Exists (of32 (avx_tail_red V0_2 X (Z.shiftr (batch_pre - batch_2) 2) (Z.shiftr batch_2 2))).
  entailer!.
Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_3 : load_tail_reduce_minmax_f32_partial_solve_wit_3.
Proof.
  unfold load_tail_reduce_minmax_f32_partial_solve_wit_3;
  intros num_elements_pre input_pre qcpp_vmax_pre max_pre M0 V LL idx n base input kk num_elements dflt PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9; intros.
  assert (Hpos : 0 < n - idx - kk) by lia.
  entailer!.
  pose proof (FloatArray.full_split_to_missing_i input 0 (n - idx - kk) (sublist (idx + kk) n LL) dflt ltac:(lia)) as S.
  sep_apply S.
  entailer!.
Qed.

Lemma proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_7 : load_tail_reduce_minmax_f32_partial_solve_wit_7.
Proof.
  unfold load_tail_reduce_minmax_f32_partial_solve_wit_7; intros _;
  unfold load_tail_reduce_minmax_f32_partial_solve_wit_7_aux;
  intros num_elements_pre input_pre qcpp_vmax_pre max_pre M0 V LL idx n base input kk num_elements PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  repeat rewrite sizeof_float in *.
  assert (HZ : Zlength (avx_tail_vec V LL idx kk) = 8) by (apply Zlength_avx_tail_vec; assumption).
  assert (HZ2 : Zlength (avx_tail_vec V LL idx (num_elements_pre - num_elements)) = 8) by (apply Zlength_avx_tail_vec; assumption).
  entailer!.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure; left; intros.
  repeat rewrite sizeof_float in *.
  assert (HZ : Zlength V0 = 8) by (destruct PreH5 as [HZ _]; exact HZ).
  assert (H1 : Z.shiftr (batch_pre - batch) 2 + Z.shiftr batch 2 <= Z.shiftr batch_pre 2) by klia.
  assert (H2 : 0 <= Z.shiftr (batch_pre - batch) 2) by klia.
  assert (H3 : Z.shiftr batch 2 < 8) by klia.
  assert (H4 : 0 <= Z.shiftr batch 2) by klia.
  entailer!.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31.
Proof.
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31; intros _;
  unfold xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_aux; intros.
  repeat rewrite sizeof_float in *.
  assert (HZ : Zlength V0 = 8) by (destruct PreH5 as [HZ _]; exact HZ).
  assert (H1 : Z.shiftr (batch_pre - batch) 2 + Z.shiftr batch 2 <= Z.shiftr batch_pre 2) by klia.
  assert (H2 : 0 <= Z.shiftr (batch_pre - batch) 2) by klia.
  assert (H3 : Z.shiftr batch 2 < 8) by klia.
  assert (H4 : 0 <= Z.shiftr batch 2) by klia.
  rewrite Z.mul_0_l, Z.add_0_r.
  entailer!.
Qed.
