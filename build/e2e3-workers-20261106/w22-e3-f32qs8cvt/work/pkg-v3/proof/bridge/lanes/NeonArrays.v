(* Separation-logic and list facts used by the entail / return witnesses of the f32-qs8-vcvt NEON kernel proof.
   The symbolic execution leaves the input as nested pieces sublist 0 4 (sublist 4 e (...)); the lemmas below are
   unconditional on the list lengths (only inequalities between the indices are needed). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From CvtLanes Require Import LaneBase CvtOps NeonLanes RvvLists NeonLists Chain NeonChain NeonTail.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma Zlength_sublist_le : forall {T : Type} (l : list T) lo hi, 0 <= lo <= hi -> Zlength (sublist lo hi l) <= hi - lo.
Proof.
  intros T l lo hi H. rewrite Zlength_sublist'.
  pose proof (Nat.le_min_l (Z.to_nat hi) (length l)). lia.
Qed.

Lemma firstn_add' : forall {T : Type} (l : list T) n m, firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  intros T l n. revert l. induction n; intros l m; simpl.
  - reflexivity.
  - destruct l; simpl; [rewrite firstn_nil; reflexivity | f_equal; apply IHn].
Qed.
Lemma sublist_step : forall {T : Type} (X : list T) e m, 0 <= m -> 4 + m <= e ->
  sublist 0 4 X ++ sublist 0 m (sublist 4 e X) = sublist 0 (4 + m) X.
Proof.
  intros T X e m Hm He. unfold sublist.
  replace (Z.to_nat (4 + m)) with (4 + Z.to_nat m)%nat by lia.
  rewrite firstn_add'. rewrite !skipn_O.
  change (Z.to_nat 4) with 4%nat.
  rewrite skipn_firstn_comm. rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat m) (Z.to_nat e - 4)) with (Z.to_nat m) by lia.
  reflexivity.
Qed.

Lemma sublist_all : forall {T : Type} (X : list T) n, Zlength X <= n -> sublist 0 n X = X.
Proof.
  intros T X n H. unfold sublist. rewrite skipn_O. apply firstn_all2.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma sublist_split4 : forall {T : Type} (X : list T) n, 4 <= n -> sublist 0 4 X ++ sublist 4 n X = sublist 0 n X.
Proof.
  intros T X n H. unfold sublist. rewrite !skipn_O.
  change (Z.to_nat 4) with 4%nat.
  replace (Z.to_nat n) with (4 + (Z.to_nat n - 4))%nat at 2 by lia.
  rewrite firstn_add'. rewrite skipn_firstn_comm. reflexivity.
Qed.

Lemma sublist_nest : forall {T : Type} (l : list T) a b c e, 0 <= c -> 0 <= a <= b -> b <= e - c ->
  sublist a b (sublist c e l) = sublist (a + c) (b + c) l.
Proof.
  intros T l a b c e Hc Hab Hbe. unfold sublist.
  rewrite (skipn_firstn_comm (Z.to_nat c) (Z.to_nat e) l), firstn_firstn.
  replace (Nat.min (Z.to_nat b) (Z.to_nat e - Z.to_nat c)) with (Z.to_nat b) by lia.
  replace (Z.to_nat (a + c)) with (Z.to_nat a + Z.to_nat c)%nat by lia.
  rewrite <- skipn_skipn.
  rewrite (skipn_firstn_comm (Z.to_nat c) (Z.to_nat (b + c)) l).
  replace (Z.to_nat (b + c) - Z.to_nat c)%nat with (Z.to_nat b) by lia.
  reflexivity.
Qed.

Lemma sublist_nest0 : forall {T : Type} (l : list T) k m e, 0 <= k -> 0 <= m -> k + m <= e ->
  sublist 0 m (sublist k e l) = sublist k (k + m) l.
Proof.
  intros T l k m e Hk Hm He. rewrite sublist_nest by lia.
  replace (0 + k) with k by lia. replace (m + k) with (k + m) by lia. reflexivity.
Qed.

Lemma in_join : forall (q : Z) (X : list fp32) (n m p : Z),
  q = p + 4 * sizeof(FLOAT) -> 4 <= n -> m = n - 4 -> Zlength X <= n ->
  FloatArray.full p 4 (sublist 0 4 X) ** FloatArray.full q m (sublist 4 n X) |-- FloatArray.full p n X.
Proof.
  intros q X n m p Hq Hn Hm HX. subst q m.
  pose proof (FloatArray.full_merge_to_full p 4 n (sublist 0 4 X) (sublist 4 n X)) as H.
  rewrite (sublist_split4 X n) in H by lia. rewrite (sublist_all X n) in H by lia.
  apply H. lia.
Qed.

Lemma out_merge : forall (op k r q : Z) (L1 L2 : list Z),
  q = op + k * sizeof(CHAR) -> 0 <= k -> 0 <= r ->
  CharArray.full op k L1 ** CharArray.full q r L2 |-- CharArray.full op (k + r) (L1 ++ L2).
Proof.
  intros op k r q L1 L2 Hq Hk Hr. subst q.
  pose proof (CharArray.full_merge_to_full op k (k + r) L1 L2) as H.
  replace (k + r - k) with r in H by lia.
  apply H. lia.
Qed.

Lemma cvt8_exp : forall zp sc b0 b1, Zlength b0 = 4 -> Zlength b1 = 4 ->
  neon_vqmovn_s16_list (neon_vqaddq_s16_list
    (neon_vcombine_s16_list
      (neon_vqmovn_s32_list (neon_vcvtnq_s32_f32_list (neon_vmulq_f32_list (neon_vld1q_f32_list b0) (neon_dup_list (bits32 sc) 4))))
      (neon_vqmovn_s32_list (neon_vcvtnq_s32_f32_list (neon_vmulq_f32_list (neon_vld1q_f32_list b1) (neon_dup_list (bits32 sc) 4)))))
    (neon_dup_list zp 8)) = cvt_neon_list zp sc (b0 ++ b1).
Proof. intros. exact (cvt8_eq zp sc b0 b1 H H0). Qed.

Ltac kst := repeat rewrite Z.shiftr_div_pow2 in * by lia; try change (2 ^ 2) with 4 in *; try rewrite sizeof_float in *; try rewrite sizeof_char in *; Z.to_euclidean_division_equations; lia.

(* Zlength of a nested sublist expression: equalities and lower bounds *)
Ltac zlen :=
  lazymatch goal with
  | |- Zlength (sublist ?lo ?hi ?l) = _ => rewrite (Zlength_sublist lo hi l); [kst | split; [kst | zlen_le]]
  | |- Zlength (?x ++ ?y) = _ => repeat rewrite Zlength_app; repeat (rewrite Zlength_sublist by (split; [kst | zlen_le])); kst
  | |- Zlength ?A = _ => kst
  end
with zlen_le :=
  lazymatch goal with
  | |- ?hi <= Zlength (sublist ?lo2 ?hi2 ?l2) => rewrite (Zlength_sublist lo2 hi2 l2); [kst | split; [kst | zlen_le]]
  | |- _ <= Zlength ?A => kst
  end.

Ltac join1 :=
  match goal with
  | |- context[FloatArray.full ?q ?m (sublist 4 ?n ?X)] =>
    match goal with
    | |- context[FloatArray.full ?p 4 (sublist 0 4 X)] => sep_apply (in_join q X n m p)
    end
  end.

Ltac solve_side := first [ kst | (eapply Z.le_trans; [apply Zlength_sublist_le; kst | kst]) ].

Lemma cvt_split : forall zp sc (A : list fp32) k m, 0 <= k -> 0 <= m -> k + m <= Zlength A ->
  cvt_neon_list zp sc (sublist 0 k A) ++ cvt_neon_list zp sc (sublist k (k + m) A) = cvt_neon_list zp sc (sublist 0 (k + m) A).
Proof.
  intros zp sc A k m Hk Hm HA. unfold cvt_neon_list. rewrite <- map_app. f_equal.
  symmetry. apply (sublist_split 0 (k + m) k A); lia.
Qed.

Lemma sublist_cat : forall {T : Type} (A : list T) a1 b1 a2 b2, 0 <= a1 -> a1 <= b1 -> b1 = a2 -> a2 <= b2 -> b2 <= Zlength A ->
  sublist a1 b1 A ++ sublist a2 b2 A = sublist a1 b2 A.
Proof.
  intros T A a1 b1 a2 b2 H1 H2 H3 H4 H5. subst a2.
  symmetry. apply (sublist_split a1 b2 b1 A); lia.
Qed.

Lemma cvt_split2 : forall zp sc (A : list fp32) k e, 0 <= k -> k <= e -> e <= Zlength A ->
  cvt_neon_list zp sc (sublist 0 k A) ++ cvt_neon_list zp sc (sublist k e A) = cvt_neon_list zp sc (sublist 0 e A).
Proof.
  intros zp sc A k e Hk Hm HA. unfold cvt_neon_list. rewrite <- map_app. f_equal.
  symmetry. apply (sublist_split 0 e k A); lia.
Qed.

Ltac to_entail := match goal with H : ?P ?m |- ?Q ?m => revert H; revert m; change (P |-- Q) end.

Ltac bcase b :=
  match goal with
  | H1 : b <> 0, H2 : b < 8 * sizeof ( FLOAT ), H4 : b % 4 = 0, H5 : 0 <= b |- _ =>
    let Hq := fresh "Hq" in
    assert (Hq : b = 4 \/ b = 8 \/ b = 12 \/ b = 16 \/ b = 20 \/ b = 24 \/ b = 28)
      by (rewrite sizeof_float in H2; Z.to_euclidean_division_equations; lia);
    clear H1 H2 H4 H5;
    destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|Hq]]]]]]; subst b; vm_compute; first [ reflexivity | lia ]
  end.

Definition ghostP (P : Prop) : Prop := P.

Ltac evl := repeat match goal with
  | |- context [Z.land (Z.shiftr ?a ?b) ?c] =>
      let v := eval vm_compute in (Z.land (Z.shiftr a b) c) in change (Z.land (Z.shiftr a b) c) with v
  | |- context [Z.shiftr ?a ?b] =>
      let v := eval vm_compute in (Z.shiftr a b) in change (Z.shiftr a b) with v
  end.

Lemma Zlength_cvt : forall zp sc F, Zlength (cvt_neon_list zp sc F) = Zlength F.
Proof. intros. unfold cvt_neon_list. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma lanes_in_cvt : forall zp sc F, lanes_in (-128) 127 (cvt_neon_list zp sc F).
Proof.
  intros. unfold lanes_in, cvt_neon_list. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx. destruct Hx as [y [Hy _]]. subst x.
  unfold cvt_neon_lane, neon_vqmovn_s16, sat. lia.
Qed.

Lemma sublist_cvt : forall zp sc lo hi F, sublist lo hi (cvt_neon_list zp sc F) = cvt_neon_list zp sc (sublist lo hi F).
Proof. intros. unfold cvt_neon_list, sublist. rewrite firstn_map, skipn_map. reflexivity. Qed.

Lemma sublist_Znth1 : forall (V : list Z) o, 0 <= o -> o + 1 <= Zlength V -> sublist o (o + 1) V = [Znth o V 0].
Proof.
  intros V o Ho HV. apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_sublist by lia. rewrite Zlength_cons, Zlength_nil. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia. rewrite Znth_sublist by lia.
    assert (j = 0) by lia. subst j. replace (0 + o) with o by lia. reflexivity.
Qed.

Lemma sublist_Znth2 : forall (V : list Z) o, 0 <= o -> o + 2 <= Zlength V -> sublist o (o + 2) V = [Znth o V 0; Znth (o + 1) V 0].
Proof.
  intros V o Ho HV. apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_sublist by lia. rewrite !Zlength_cons, Zlength_nil. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia. rewrite Znth_sublist by lia.
    assert (j = 0 \/ j = 1) as [-> | ->] by lia.
    + replace (0 + o) with o by lia. reflexivity.
    + replace (1 + o) with (o + 1) by lia. reflexivity.
Qed.

Lemma sublist_Znth4 : forall (V : list Z) o, 0 <= o -> o + 4 <= Zlength V ->
  sublist o (o + 4) V = [Znth o V 0; Znth (o + 1) V 0; Znth (o + 2) V 0; Znth (o + 3) V 0].
Proof.
  intros V o Ho HV. apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_sublist by lia. rewrite !Zlength_cons, Zlength_nil. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia. rewrite Znth_sublist by lia.
    assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]] by lia.
    + replace (0 + o) with o by lia. reflexivity.
    + replace (1 + o) with (o + 1) by lia. reflexivity.
    + replace (2 + o) with (o + 2) by lia. reflexivity.
    + replace (3 + o) with (o + 3) by lia. reflexivity.
Qed.

Lemma vext_vext : forall V a b, Zlength V = 8 -> 0 <= a -> 0 <= b -> a + b <= 8 ->
  neon_vext_s8_list a (neon_vext_s8_list b V V) (neon_vext_s8_list b V V) = neon_vext_s8_list (a + b) V V.
Proof.
  intros V a b HV Ha Hb Hab. apply (proj2 (list_eq_ext _ _ 0)). rewrite !Zlength_nvext. split; [reflexivity |].
  intros j Hj. rewrite (Znth_nvext a _ _ j) by lia. rewrite (Znth_nvext (a + b) V V j) by lia.
  destruct (a + j <? 8) eqn:E1; [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1].
  - rewrite Znth_nvext by lia.
    destruct (b + (a + j) <? 8) eqn:E2; destruct (a + b + j <? 8) eqn:E3;
      repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H end;
      first [ (f_equal; lia) | (exfalso; lia) ].
  - rewrite Znth_nvext by lia.
    destruct (b + (a + j - 8) <? 8) eqn:E2; destruct (a + b + j <? 8) eqn:E3;
      repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H end;
      first [ (f_equal; lia) | (exfalso; lia) ].
Qed.

Lemma st32z : forall V, Zlength V = 8 -> lanes_in (-128) 127 V ->
  neon_vst1_lane_u32_list (neon_vreinterpret_u32_s8_list V) 0 = sublist 0 4 V.
Proof.
  intros V HV HL. unfold neon_vst1_lane_u32_list, neon_vreinterpret_u32_s8_list.
  rewrite Znth_vgen by lia. cbv beta. rewrite !Z.mul_0_r, !Z.add_0_l.
  rewrite u32_rt by (apply lanes_in_Znth; [exact HL | lia]).
  replace (sublist 0 4 V) with (sublist 0 (0 + 4) V) by reflexivity.
  rewrite sublist_Znth4 by lia. rewrite !Z.add_0_l. reflexivity.
Qed.

Lemma st16z : forall V, Zlength V = 8 -> lanes_in (-128) 127 V ->
  neon_vst1_lane_u16_list (neon_vreinterpret_u16_s8_list V) 0 = sublist 0 2 V.
Proof.
  intros V HV HL. unfold neon_vst1_lane_u16_list, neon_vreinterpret_u16_s8_list.
  rewrite Znth_vgen by lia. cbv beta. rewrite !Z.mul_0_r, !Z.add_0_l.
  rewrite u16_rt by (apply lanes_in_Znth; [exact HL | lia]).
  replace (sublist 0 2 V) with (sublist 0 (0 + 2) V) by reflexivity.
  rewrite sublist_Znth2 by lia. rewrite !Z.add_0_l. reflexivity.
Qed.

Lemma st8z : forall V, Zlength V = 8 -> neon_vst1_lane_s8_list V 0 = sublist 0 1 V.
Proof.
  intros V HV. unfold neon_vst1_lane_s8_list.
  replace (sublist 0 1 V) with (sublist 0 (0 + 1) V) by reflexivity.
  rewrite sublist_Znth1 by lia. reflexivity.
Qed.

Lemma st16o : forall V o, Zlength V = 8 -> lanes_in (-128) 127 V -> 0 <= o -> o <= 6 ->
  neon_vst1_lane_u16_list (neon_vreinterpret_u16_s8_list (neon_vext_s8_list o V V)) 0 = sublist o (o + 2) V.
Proof.
  intros V o HV HL Ho Ho6. unfold neon_vst1_lane_u16_list, neon_vreinterpret_u16_s8_list.
  rewrite Znth_vgen by lia. cbv beta. rewrite !Z.mul_0_r, !Z.add_0_l.
  rewrite (Znth_nvext o V V 0) by lia. rewrite (Znth_nvext o V V 1) by lia. rewrite Z.add_0_r.
  assert (E1 : (o <? 8) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (o + 1 <? 8) = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2.
  rewrite u16_rt by (apply lanes_in_Znth; [exact HL | lia]).
  rewrite sublist_Znth2 by lia. reflexivity.
Qed.

Lemma st8o : forall V o, Zlength V = 8 -> 0 <= o -> o <= 7 ->
  neon_vst1_lane_s8_list (neon_vext_s8_list o V V) 0 = sublist o (o + 1) V.
Proof.
  intros V o HV Ho Ho7. unfold neon_vst1_lane_s8_list.
  rewrite Znth_nvext by lia. rewrite Z.add_0_r.
  assert (E1 : (o <? 8) = true) by (apply Z.ltb_lt; lia). rewrite E1.
  rewrite sublist_Znth1 by lia. reflexivity.
Qed.


Ltac sd := first [ apply lanes_in_cvt | (rewrite ?Zlength_cvt; zlen) | kst ].

Lemma in_adv : forall (p k n q : Z) (A : list fp32),
  q = p + k * sizeof(FLOAT) -> 0 <= k -> 0 <= n -> k + n <= Zlength A ->
  FloatArray.full p k (sublist 0 k A) ** FloatArray.full q n (sublist k (k + n) A)
  |-- FloatArray.full p (k + n) (sublist 0 (k + n) A).
Proof.
  intros p k n q A Hq Hk Hn HA. subst q.
  pose proof (FloatArray.full_merge_to_full p k (k + n) (sublist 0 k A) (sublist k (k + n) A)) as H.
  replace (k + n - k) with n in H by lia.
  rewrite <- (sublist_split 0 (k + n) k A) in H by lia.
  apply H. lia.
Qed.

Lemma sublist_app_l : forall {T : Type} (l1 l2 : list T) lo hi, hi <= Zlength l1 -> sublist lo hi (l1 ++ l2) = sublist lo hi l1.
Proof.
  intros T l1 l2 lo hi H. unfold sublist. rewrite firstn_app.
  replace (Z.to_nat hi - length l1)%nat with 0%nat.
  - simpl. rewrite app_nil_r. reflexivity.
  - rewrite Zlength_correct in H. lia.
Qed.
