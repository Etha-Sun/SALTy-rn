(* VmcLists: list-level facts about the output-memory state g_mem (window writes, pair completion, initial state).
   STATEMENTS ARE FIXED (they are used by the QCP verification conditions); proofs to be completed. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Vmc.VmcSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* index facts: for 0 <= j < os, (r*os + j) / os = r and (r*os + j) mod os = j *)
Lemma cell_index : forall r j os, 0 <= j < os -> (r * os + j) / os = r /\ (r * os + j) mod os = j.
Proof.
  intros r j os H. split.
  - rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
  - rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma Zlength_g_mem : forall val cf os nout p jd0 jd1, 0 <= nout -> Zlength (g_mem val cf os nout p jd0 jd1) = nout.
Proof.
  intros. unfold g_mem. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

(* ---------------------------------------------------------------- helper lemmas *)
Lemma In_Zseq0 : forall k n, In k (Zseq 0 (Z.to_nat n)) -> 0 <= k < n.
Proof.
  intros k n H. apply In_nth with (d := 0) in H. destruct H as [i [Hi Hk]].
  rewrite Zseq_length in Hi. rewrite Zseq_nth in Hk by exact Hi. lia.
Qed.

Lemma Znth_map_Zseq : forall (f : Z -> option fp32) nout k d,
  0 <= k < nout -> Znth k (map f (Zseq 0 (Z.to_nat nout))) d = f k.
Proof.
  intros f nout k d H. unfold Znth.
  rewrite (nth_indep _ d (f 0)) by (rewrite length_map, Zseq_length; lia).
  rewrite map_nth. rewrite Zseq_nth by lia. f_equal. lia.
Qed.

Lemma Znth_some_all : forall (V : list fp32) i, 0 <= i < Zlength V ->
  Znth i (some_all V) None = Some (Znth i V fz).
Proof.
  intros V i H. unfold Znth, some_all.
  rewrite Zlength_correct in H.
  rewrite (nth_indep _ None (Some fz)) by (rewrite length_map; lia).
  rewrite map_nth. reflexivity.
Qed.

Lemma Zlength_some_all : forall V, Zlength (some_all V) = Zlength V.
Proof. intros. unfold some_all. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Zlength_mapZseq : forall (f : Z -> option fp32) nout, 0 <= nout ->
  Zlength (map f (Zseq 0 (Z.to_nat nout))) = nout.
Proof. intros. rewrite Zlength_correct, length_map, Zseq_length. lia. Qed.

Lemma Zlength_window : forall (L : list (option fp32)) (V : list fp32) nout a w,
  Zlength L = nout -> 0 <= a -> 0 <= w -> a + w <= nout -> Zlength V = w ->
  Zlength (sublist 0 a L ++ some_all V ++ sublist (a + w) nout L) = nout.
Proof.
  intros. rewrite !Zlength_app, Zlength_some_all, Zlength_sublist, Zlength_sublist by lia. lia.
Qed.

(* a window replacement: two cell functions agreeing outside the window, the second holding V inside it *)
Lemma window_general : forall (f g : Z -> option fp32) nout os rw jw w (V : list fp32),
  0 < os -> 0 <= jw -> jw + w <= os -> 0 <= w -> 0 <= rw -> rw * os + jw + w <= nout -> Zlength V = w ->
  (forall r j, 0 <= j < os -> 0 <= r * os + j < nout -> (r <> rw \/ j < jw \/ jw + w <= j) ->
     f (r * os + j) = g (r * os + j)) ->
  (forall u, 0 <= u < w -> g (rw * os + jw + u) = Some (Znth u V fz)) ->
  sublist 0 (rw * os + jw) (map f (Zseq 0 (Z.to_nat nout))) ++ some_all V ++
  sublist (rw * os + jw + w) nout (map f (Zseq 0 (Z.to_nat nout)))
  = map g (Zseq 0 (Z.to_nat nout)).
Proof.
  intros f g nout os rw jw w V Hos Hjw Hjwos Hw Hrw Hnout HV Hout Hin.
  assert (Ha : 0 <= rw * os) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hnn : 0 <= nout) by lia.
  assert (HLf : Zlength (map f (Zseq 0 (Z.to_nat nout))) = nout) by (apply Zlength_mapZseq; lia).
  assert (HLg : Zlength (map g (Zseq 0 (Z.to_nat nout))) = nout) by (apply Zlength_mapZseq; lia).
  assert (Hlen := Zlength_window _ V nout (rw * os + jw) w HLf ltac:(lia) Hw Hnout HV).
  set (a := rw * os + jw) in *.
  apply (list_eq_ext _ _ None). split.
  - rewrite Hlen, HLg. reflexivity.
  - intros k Hk. rewrite Hlen in Hk.
    rewrite (Znth_map_Zseq g nout k) by lia.
    pose proof (Z.div_mod k os ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound k os ltac:(lia)) as Hb.
    set (r := k / os) in *. set (j := k mod os) in *.
    assert (Hk' : k = r * os + j) by lia.
    assert (Hs1 : Zlength (sublist 0 a (map f (Zseq 0 (Z.to_nat nout)))) = a)
      by (rewrite Zlength_sublist by lia; lia).
    destruct (Z_lt_ge_dec k a).
    + rewrite app_Znth1 by lia.
      rewrite Znth_sublist0 by lia.
      rewrite Znth_map_Zseq by lia.
      rewrite Hk'. apply Hout; [lia | lia |].
      destruct (Z.eq_dec r rw); [subst r | left; assumption].
      right; left. subst a. lia.
    + rewrite app_Znth2 by lia. rewrite Hs1.
      destruct (Z_lt_ge_dec k (a + w)).
      * rewrite app_Znth1 by (rewrite Zlength_some_all; lia).
        rewrite Znth_some_all by lia.
        pose proof (Hin (k - a) ltac:(lia)) as H1.
        replace (a + (k - a)) with k in H1 by lia.
        rewrite H1. reflexivity.
      * rewrite app_Znth2 by (rewrite Zlength_some_all; lia).
        rewrite Zlength_some_all.
        rewrite Znth_sublist by lia.
        replace (k - a - Zlength V + (a + w)) with k by lia.
        rewrite Znth_map_Zseq by lia.
        rewrite Hk'. apply Hout; [lia | lia |].
        destruct (Z.eq_dec r rw); [subst r | left; assumption].
        right; right. subst a. lia.
Qed.

(* the cell at a (row, channel) index *)
Lemma g_cell_at : forall val cf os p jd0 jd1 r j, 0 <= j < os ->
  g_cell val cf os p jd0 jd1 (r * os + j) = if (j <? cf) && vm_done2 p jd0 jd1 r j then Some (val r j) else None.
Proof.
  intros. unfold g_cell. cbv zeta. destruct (cell_index r j os H) as [E1 E2].
  rewrite E1, E2. reflexivity.
Qed.

Lemma g_cell_some : forall val cf os p jd0 jd1 r j, 0 <= j < os -> j < cf -> vm_done2 p jd0 jd1 r j = true ->
  g_cell val cf os p jd0 jd1 (r * os + j) = Some (val r j).
Proof.
  intros. rewrite g_cell_at by assumption.
  assert (j <? cf = true) by (apply Z.ltb_lt; assumption).
  rewrite H2, H1. reflexivity.
Qed.

Lemma vm_done2_iff : forall p jd0 jd1 r j, vm_done2 p jd0 jd1 r j = true <->
  (r / 2 < p \/ (r = 2 * p /\ j < jd0) \/ (r = 2 * p + 1 /\ j < jd1)).
Proof.
  intros. unfold vm_done2.
  rewrite !orb_true_iff, !andb_true_iff, !Z.ltb_lt, !Z.eqb_eq. tauto.
Qed.

(* two states that agree whenever the cell index is in range are equal *)
Lemma g_mem_ext : forall val val' cf os nout p jd0 jd1 p' jd0' jd1',
  (forall k, 0 <= k < nout -> g_cell val cf os p jd0 jd1 k = g_cell val' cf os p' jd0' jd1' k) ->
  g_mem val cf os nout p jd0 jd1 = g_mem val' cf os nout p' jd0' jd1'.
Proof.
  intros. unfold g_mem. apply map_ext_in. intros k Hk. apply H. apply In_Zseq0. exact Hk.
Qed.

(* index decomposition *)
Lemma cell_decomp : forall k os, 0 < os ->
  exists r j, k = r * os + j /\ 0 <= j < os /\ r = k / os /\ j = k mod os.
Proof.
  intros k os H. exists (k / os), (k mod os).
  pose proof (Z.div_mod k os ltac:(lia)). pose proof (Z.mod_pos_bound k os H).
  repeat split; lia.
Qed.

(* same statement as g_mem_jd1_irrelevant below (helper placed early because the alias lemma uses it) *)
Lemma g_mem_jd1_irr_aux : forall (val : Z -> Z -> fp32) cf os nout R p jd0 jd1 jd1',
  0 < cf -> cf <= os -> 0 <= p -> 2 * p = R - 1 -> nout = (R - 1) * os + cf ->
  g_mem val cf os nout p jd0 jd1 = g_mem val cf os nout p jd0 jd1'.
Proof.
  intros val cf os nout R p jd0 jd1 jd1' Hcf Hcfos Hp HR Hnout.
  assert (Hos : 0 < os) by lia.
  apply g_mem_ext. intros k Hk.
  destruct (cell_decomp k os Hos) as [r [j [Hk' [Hj [Hr Hj']]]]].
  rewrite Hk'. rewrite !g_cell_at by lia.
  assert (Hne : r <> 2 * p + 1).
  { intro Hr1. subst r. nia. }
  assert (E : vm_done2 p jd0 jd1 r j = vm_done2 p jd0 jd1' r j).
  { apply eq_true_iff_eq. rewrite !vm_done2_iff. lia. }
  rewrite E. reflexivity.
Qed.

(* the initial state is empty when the output stride is positive *)
Lemma g_mem_init_pos : forall (val : Z -> Z -> fp32) cf os nout,
  0 < cf -> 0 < os -> g_mem val cf os nout 0 0 0 = none_all nout.
Proof.
  intros val cf os nout Hcf Hos.
  unfold none_all.
  replace (repeat None (Z.to_nat nout))
    with (map (fun _ : Z => @None fp32) (Zseq 0 (Z.to_nat nout))).
  2:{ clear. generalize (Z.to_nat nout) as n. generalize 0 as s.
      intros s n. revert s. induction n; intros s; simpl; [ reflexivity | f_equal; apply IHn ]. }
  unfold g_mem. apply map_ext_in. intros k Hk.
  apply In_Zseq0 in Hk.
  destruct (cell_decomp k os Hos) as [r [j [Hk' [Hj [Hr Hj']]]]].
  assert (Hr0 : 0 <= r) by (destruct (Z_lt_ge_dec r 0); [ nia | lia ]).
  rewrite Hk'. rewrite g_cell_at by lia.
  destruct (vm_done2 0 0 0 r j) eqn:E.
  - rewrite vm_done2_iff in E. clear Hk' Hr Hj'. exfalso. destruct E as [E | [[E1 E2] | [E1 E2]]].
    + pose proof (Z.div_pos r 2 Hr0 ltac:(lia)). lia.
    + lia.
    + lia.
  - rewrite andb_false_r. reflexivity.
Qed.

(* the statement g_mem_init (below) fails for a negative output stride: os = -1, cf = 1, nout = 2, cell 1 is Some *)
Lemma g_mem_init_counterexample :
  g_mem (fun _ _ => fz) 1 (-1) 2 0 0 0 <> none_all 2.
Proof.
  intro H. vm_compute in H. discriminate H.
Qed.

(* write window of row 2p at channels [jd0, jd0+w) *)
Lemma g_mem_write0 : forall (val : Z -> Z -> fp32) cf os nout R p jd0 jd1 w (V : list fp32),
  0 < cf -> cf <= os -> 0 <= p -> 0 <= jd0 -> 0 <= w -> jd0 + w <= cf ->
  2 * p <= R - 1 -> nout = (R - 1) * os + cf ->
  Zlength V = w -> (forall u, 0 <= u < w -> Znth u V fz = val (2 * p) (jd0 + u)) ->
  sublist 0 (2 * p * os + jd0) (g_mem val cf os nout p jd0 jd1) ++ some_all V ++
  sublist (2 * p * os + jd0 + w) nout (g_mem val cf os nout p jd0 jd1)
  = g_mem val cf os nout p (jd0 + w) jd1.
Proof.
  intros val cf os nout R p jd0 jd1 w V Hcf Hcfos Hp Hjd0 Hw Hjdw HR Hnout HV HVu.
  assert (Hos : 0 < os) by lia.
  assert (Hm : 0 <= (R - 1 - 2 * p) * os) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hb : 2 * p * os + jd0 + w <= nout) by nia.
  assert (Hp2 : 0 <= 2 * p * os) by (apply Z.mul_nonneg_nonneg; lia).
  unfold g_mem.
  refine (window_general _ _ nout os (2 * p) jd0 w V Hos Hjd0 _ Hw _ Hb HV _ _); [lia | lia | | ].
  - intros r j Hj Hr Hd.
    rewrite !g_cell_at by lia.
    assert (E : vm_done2 p jd0 jd1 r j = vm_done2 p (jd0 + w) jd1 r j).
    { apply eq_true_iff_eq. rewrite !vm_done2_iff. lia. }
    rewrite E. reflexivity.
  - intros u Hu.
    replace (2 * p * os + jd0 + u) with (2 * p * os + (jd0 + u)) by lia.
    rewrite g_cell_some; [ | lia | lia | rewrite vm_done2_iff; lia ].
    rewrite (HVu u Hu). reflexivity.
Qed.

(* write window of row 2p+1 at channels [jd1, jd1+w) (the row exists) *)
Lemma g_mem_write1 : forall (val : Z -> Z -> fp32) cf os nout R p jd0 jd1 w (V : list fp32),
  0 < cf -> cf <= os -> 0 <= p -> 0 <= jd1 -> 0 <= w -> jd1 + w <= cf ->
  2 * p + 1 <= R - 1 -> nout = (R - 1) * os + cf ->
  Zlength V = w -> (forall u, 0 <= u < w -> Znth u V fz = val (2 * p + 1) (jd1 + u)) ->
  sublist 0 ((2 * p + 1) * os + jd1) (g_mem val cf os nout p jd0 jd1) ++ some_all V ++
  sublist ((2 * p + 1) * os + jd1 + w) nout (g_mem val cf os nout p jd0 jd1)
  = g_mem val cf os nout p jd0 (jd1 + w).
Proof.
  intros val cf os nout R p jd0 jd1 w V Hcf Hcfos Hp Hjd1 Hw Hjdw HR Hnout HV HVu.
  assert (Hos : 0 < os) by lia.
  assert (Hm : 0 <= (R - 1 - (2 * p + 1)) * os) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hb : (2 * p + 1) * os + jd1 + w <= nout) by nia.
  assert (Hp2 : 0 <= (2 * p + 1) * os) by (apply Z.mul_nonneg_nonneg; lia).
  unfold g_mem.
  refine (window_general _ _ nout os (2 * p + 1) jd1 w V Hos Hjd1 _ Hw _ Hb HV _ _); [lia | lia | | ].
  - intros r j Hj Hr Hd.
    rewrite !g_cell_at by lia.
    assert (E : vm_done2 p jd0 jd1 r j = vm_done2 p jd0 (jd1 + w) r j).
    { apply eq_true_iff_eq. rewrite !vm_done2_iff. lia. }
    rewrite E. reflexivity.
  - intros u Hu.
    replace ((2 * p + 1) * os + jd1 + u) with ((2 * p + 1) * os + (jd1 + u)) by lia.
    rewrite g_cell_some; [ | lia | lia | rewrite vm_done2_iff; lia ].
    rewrite (HVu u Hu). reflexivity.
Qed.

(* aliased second store (last row pair of an odd row count: o1 = o0): it rewrites cells that are already finished *)
Lemma g_mem_write_alias : forall (val : Z -> Z -> fp32) cf os nout R p jd0 jd1 jd1' w (V : list fp32),
  0 < cf -> cf <= os -> 0 <= p -> 0 <= jd1 -> 0 <= w -> jd1 + w <= jd0 -> jd0 <= cf ->
  2 * p = R - 1 -> nout = (R - 1) * os + cf ->
  Zlength V = w -> (forall u, 0 <= u < w -> Znth u V fz = val (2 * p) (jd1 + u)) ->
  sublist 0 (2 * p * os + jd1) (g_mem val cf os nout p jd0 jd1) ++ some_all V ++
  sublist (2 * p * os + jd1 + w) nout (g_mem val cf os nout p jd0 jd1)
  = g_mem val cf os nout p jd0 jd1'.
Proof.
  intros val cf os nout R p jd0 jd1 jd1' w V Hcf Hcfos Hp Hjd1 Hw Hjdw Hjd0 HR Hnout HV HVu.
  assert (Hos : 0 < os) by lia.
  rewrite <- (g_mem_jd1_irr_aux val cf os nout R p jd0 jd1 jd1') by lia.
  assert (Hb : 2 * p * os + jd1 + w <= nout) by nia.
  assert (Hp2 : 0 <= 2 * p * os) by (apply Z.mul_nonneg_nonneg; lia).
  unfold g_mem.
  refine (window_general _ _ nout os (2 * p) jd1 w V Hos Hjd1 _ Hw _ Hb HV _ _); [lia | lia | | ].
  - intros r j Hj Hr Hd. reflexivity.
  - intros u Hu.
    replace (2 * p * os + jd1 + u) with (2 * p * os + (jd1 + u)) by lia.
    rewrite g_cell_some; [ | lia | lia | rewrite vm_done2_iff; lia ].
    rewrite (HVu u Hu). reflexivity.
Qed.

(* a pair is finished when both of its rows are finished *)
Lemma g_mem_pair_done : forall (val : Z -> Z -> fp32) cf os nout p,
  0 < cf -> cf <= os ->
  g_mem val cf os nout p cf cf = g_mem val cf os nout (p + 1) 0 0.
Proof.
  intros val cf os nout p Hcf Hcfos.
  assert (Hos : 0 < os) by lia.
  apply g_mem_ext. intros k Hk.
  destruct (cell_decomp k os Hos) as [r [j [Hk' [Hj [Hr Hj']]]]].
  rewrite Hk'. rewrite !g_cell_at by lia.
  assert (E : ((j <? cf) && vm_done2 p cf cf r j) = ((j <? cf) && vm_done2 (p + 1) 0 0 r j)).
  { destruct (j <? cf) eqn:Ej; [ | reflexivity ].
    apply Z.ltb_lt in Ej. simpl.
    apply eq_true_iff_eq. rewrite !vm_done2_iff. clear Hk' Hr Hj' Hk.
    pose proof (Z.div_mod r 2 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound r 2 ltac:(lia)) as D2.
    split; intros H; lia. }
  rewrite E. reflexivity.
Qed.

(* nothing is finished at the start *)
Lemma g_mem_init : forall (val : Z -> Z -> fp32) cf os nout,
  0 < cf -> g_mem val cf os nout 0 0 0 = none_all nout.
Proof.
  (* NOT PROVABLE as stated: false for os < 0 (see g_mem_init_counterexample below); proved for 0 < os
     as g_mem_init_pos.  The statement is fixed, so this stays Admitted and is reported. *)
Admitted.

(* the state does not depend on the second row's progress when that row does not exist *)
Lemma g_mem_jd1_irrelevant : forall (val : Z -> Z -> fp32) cf os nout R p jd0 jd1 jd1',
  0 < cf -> cf <= os -> 0 <= p -> 2 * p = R - 1 -> nout = (R - 1) * os + cf ->
  g_mem val cf os nout p jd0 jd1 = g_mem val cf os nout p jd0 jd1'.
Proof. intros. eapply g_mem_jd1_irr_aux; eauto. Qed.