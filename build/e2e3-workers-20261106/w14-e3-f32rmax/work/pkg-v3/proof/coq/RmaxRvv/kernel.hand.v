Lemma fl_merge : forall p k r (l1 l2 : list fp32) q,
  0 <= k -> 0 <= r -> q = p + k * sizeof_front_end_type FET_float ->
  FloatArray.full p k l1 ** FloatArray.full q r l2 |-- FloatArray.full p (k + r) (l1 ++ l2).
Proof.
  intros p k r l1 l2 q Hk Hr Hq. subst q.
  pose proof (FloatArray.full_merge_to_full p k (k + r) l1 l2 ltac:(lia)) as H.
  replace (k + r - k) with r in H by lia. exact H.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1 : xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1.
Proof.
  unfold xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1; left; intros.
  assert (HN : 0 < Z.shiftr batch_pre 2) by (ksh; lia).
  sep_apply (FloatArray.full_split_to_full input_pre retval (Z.shiftr batch_pre 2) X).
  replace (Z.shiftr batch_pre 2 - (Z.shiftr batch_pre 2 - retval)) with retval by lia.
  Exists (app (vle32_list retval X) T).
  entailer!.
  - rewrite <- PreH2. rewrite rv_vle32_sub by lia.
    apply rv_mx_base. rewrite Zlength_bitsl. lia.
  - rewrite <- PreH2. apply rv_room_init; [lia|]. rewrite PreH2. exact (PreH3 _ HN).
  - rewrite Zlength_app, rv_Zlength_vle32 by lia. lia.
  - lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2 : xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2.
Proof.
  unfold xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2; left; intros.
  rewrite <- PreH10 in *.
  subst input.
  sep_apply (FloatArray.full_split_to_full (input_pre + (N - avl) * sizeof_front_end_type FET_float) retval_2 avl (sublist (N - avl) N X) ltac:(lia)).
  sep_apply (fl_merge input_pre (N - avl) retval_2 (sublist 0 (N - avl) X) (sublist 0 retval_2 (sublist (N - avl) N X)) (input_pre + (N - avl) * sizeof_front_end_type FET_float) ltac:(lia) ltac:(lia) eq_refl).
  Exists (vfmax_tu_list retval_2 V_2 (app (vle32_list retval_2 (sublist (N - avl) N X)) T_2)).
  entailer!.
  - rewrite (rv_chunkP fz X N (N - avl) retval_2) by lia.
    rewrite (rv_sub_subP fz X retval_2 avl (N - avl) N) by lia.
    replace (N - avl + retval_2) with (N - (avl - retval_2)) by lia.
    replace (retval_2 + (N - avl)) with (N - (avl - retval_2)) by lia.
    replace (avl + (N - avl)) with N by lia.
    cancel.
  - replace (N - (avl - retval_2)) with ((N - avl) + retval_2) by lia.
    assert (Hv0 : vsl_app vf N <= @N@).
    { match goal with H : vsl_ok @N@ vf |- _ => pose proof (H N ltac:(lia)) as Hr end.
      unfold vsl_app, vsetvl_rel in *. lia. }
    apply (rv_mx_step (bitsl X) V_2 _ (N - avl) retval_2 (vsl_app vf N) @N@).
    + lia.
    + lia.
    + rewrite Zlength_bitsl. lia.
    + assumption.
    + apply (rv_room_le @N@ avl); [assumption|lia|lia].
    + exact Hv0.
    + apply (nnl_mono (bitsl X) N); [lia|].
      apply no_nan_list_nnl; [lia|assumption].
    + intros j Hj.
      rewrite app_Znth1 by (rewrite rv_Zlength_vle32; lia).
      rewrite rv_Znth_vle32 by lia.
      rewrite Znth_sublist by lia.
      replace (j + (N - avl)) with (N - avl + j) by lia.
      rewrite Znth_bitsl by lia. reflexivity.
    + assumption.
  - apply rv_room_step; [assumption|lia].
  - rewrite rv_Zlength_vfmax. assumption.
  all: try reflexivity.
  all: lia.
Qed.

Lemma proof_of_xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1 : xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1.
Proof.
  unfold xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1; left; intros.
  subst avl. rewrite Z.sub_0_r in *.
  rewrite <- PreH7 in *.
  rewrite !Znth0_cons in PreH1.
  assert (Hr : retval_2 = rmax_values Init N X).
  { rewrite <- (of32_bits32 retval_2). rewrite PreH1.
    unfold vredmax_val, rmax_values.
    rewrite (rv_mx_fold (sublist 0 N (bitsl X)) V (vsl_app vf N) (bits32 Init)).
    - unfold rmax_bits. rewrite sublist_self; [reflexivity|].
      rewrite Zlength_bitsl. lia.
    - rewrite <- PreH21. lia.
    - exact PreH17.
    - apply bits32_range.
    - exact PreH18.
    - intros i Hi. rewrite Zlength_sublist in Hi by (rewrite Zlength_bitsl; lia).
      rewrite Znth_sublist0 by lia.
      split.
      + apply bitsl_range. lia.
      + apply (no_nan_list_nnl X N); [lia|assumption|lia]. }
  rewrite (sublist_self X N) by lia.
  rewrite Z.mul_0_l, Z.add_0_r.
  rewrite Hr.
  entailer!.
Qed.
