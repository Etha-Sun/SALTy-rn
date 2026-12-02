(* Lane algebra for the f32 rmax RVV u8v kernel (VLEN independent).
   Values are 32-bit patterns (Z); the order is the key order of Core.v and all lemmas assume NaN-free data. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From RmaxF32 Require Import LaneBase Core.
From RvvLib Require Import RvvLanes.
Import Snaive_C_Rules64.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* The accumulator lanes V[0,vl0) hold exactly the values of the consumed prefix P: every lane is an
   element of P and every element of P is key-bounded by some lane. *)
Definition mx_inv (P : list Z) (vl0 : Z) (V : list Z) : Prop :=
  (forall j, 0 <= j < vl0 -> exists i, 0 <= i < Zlength P /\ Znth j V 0 = Znth i P 0) /\
  (forall i, 0 <= i < Zlength P -> exists j, 0 <= j < vl0 /\ key (Znth i P 0) <= key (Znth j V 0)).

(* the remaining AVL fits into the first vl (or the first vl was VLMAX), so every later vl <= vl0 *)
Definition vl_room (N batch vl0 : Z) : Prop := batch <= vl0 \/ vl0 = N.

Lemma rv_sublist_0_0 : forall (l : list Z), sublist 0 0 l = nil.
Proof. intros; unfold sublist; simpl; reflexivity. Qed.

Lemma rv_sublist_snoc : forall (l : list Z) i n,
  Zlength l = n -> 0 <= i < n -> sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros. rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.

(* ---- generated lane lists ---- *)
Lemma rv_Zlength_vle32 : forall vl (L : list fp32), 0 <= vl -> Zlength (vle32_list vl L) = vl.
Proof. intros vl L H. unfold vle32_list. apply Zlength_vgen. exact H. Qed.

Lemma rv_Znth_vle32 : forall vl (L : list fp32) j, 0 <= j < vl -> Znth j (vle32_list vl L) 0 = bits32 (Znth j L fz).
Proof. intros vl L j H. unfold vle32_list. exact (Znth_vgen (fun j => bits32 (Znth j L fz)) vl j 0 H). Qed.

Lemma rv_vle32_sub : forall (X : list fp32) r, 0 <= r <= Zlength X -> vle32_list r X = sublist 0 r (bitsl X).
Proof.
  intros X r Hr.
  assert (HB : Zlength (bitsl X) = Zlength X) by apply Zlength_bitsl.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite rv_Zlength_vle32 by lia. rewrite Zlength_sublist by lia. lia.
  - intros i Hi. rewrite rv_Zlength_vle32 in Hi by lia.
    rewrite rv_Znth_vle32 by lia.
    rewrite Znth_sublist0 by lia. rewrite Znth_bitsl by lia. reflexivity.
Qed.

Lemma rv_Zlength_vfmax : forall vl (M Y : list Z), Zlength (vfmax_tu_list vl M Y) = Zlength M.
Proof. intros. unfold vfmax_tu_list. apply Zlength_vgen. apply Zlength_nonneg. Qed.

Lemma rv_Znth_vfmax : forall vl (M Y : list Z) j, 0 <= j < Zlength M ->
  Znth j (vfmax_tu_list vl M Y) 0 = if j <? vl then rvv_fmax (Znth j M 0) (Znth j Y 0) else Znth j M 0.
Proof.
  intros vl M Y j H. unfold vfmax_tu_list.
  exact (Znth_vgen (fun j => if j <? vl then rvv_fmax (Znth j M 0) (Znth j Y 0) else Znth j M 0) (Zlength M) j 0 H).
Qed.

(* ---- mx_inv ---- *)
Lemma rv_mx_base : forall (A T : list Z) r,
  0 <= r <= Zlength A -> mx_inv (sublist 0 r A) r (sublist 0 r A ++ T).
Proof.
  intros A T r Hr.
  assert (HS : Zlength (sublist 0 r A) = r) by (rewrite Zlength_sublist by lia; lia).
  split; intros j Hj.
  - exists j. split; [lia|]. rewrite app_Znth1 by lia. reflexivity.
  - exists j. split; [lia|]. rewrite app_Znth1 by lia. lia.
Qed.

Lemma rv_mx_step : forall (A V W : list Z) k r vl0 N,
  0 <= k -> 0 <= r -> k + r <= Zlength A -> Zlength V = N -> r <= vl0 -> vl0 <= N ->
  nnl A (k + r) ->
  (forall j, 0 <= j < r -> Znth j W 0 = Znth (k + j) A 0) ->
  mx_inv (sublist 0 k A) vl0 V ->
  mx_inv (sublist 0 (k + r) A) vl0 (vfmax_tu_list r V W).
Proof.
  intros A V W k r vl0 N Hk Hr Hkr HV Hrv Hvn Hnn HW [H1 H2].
  assert (HPk : Zlength (sublist 0 k A) = k) by (rewrite Zlength_sublist by lia; lia).
  assert (HPkr : Zlength (sublist 0 (k + r) A) = k + r) by (rewrite Zlength_sublist by lia; lia).
  split; [intros j Hj | intros i Hj].
  - rewrite rv_Znth_vfmax by lia.
    destruct (Z.ltb_spec j r) as [Hjr|Hjr].
    + destruct (H1 j) as [i [Hi Ei]]; [lia|].
      rewrite HPk in Hi.
      assert (Hv : isnanb (Znth j V 0) = false).
      { rewrite Ei. rewrite (Znth_sublist0 0 i k A) by lia. apply Hnn. lia. }
      assert (Hw : isnanb (Znth j W 0) = false).
      { rewrite HW by lia. apply Hnn. lia. }
      rewrite (rvv_fmax_nn _ _ Hv Hw).
      destruct (kmax_cases (Znth j V 0) (Znth j W 0)) as [E|E]; rewrite E.
      * exists i. split; [lia|]. rewrite Ei.
        rewrite (Znth_sublist0 0 i k A) by lia. rewrite (Znth_sublist0 0 i (k + r) A) by lia.
        reflexivity.
      * rewrite HW by lia.
        exists (k + j). split; [lia|]. rewrite (Znth_sublist0 0 (k + j) (k + r) A) by lia. reflexivity.
    + destruct (H1 j) as [i [Hi Ei]]; [lia|].
      rewrite HPk in Hi.
      exists i. split; [lia|]. rewrite Ei.
      rewrite (Znth_sublist0 0 i k A) by lia. rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      reflexivity.
  - rewrite HPkr in Hj.
    destruct (Z_lt_dec i k) as [Hik|Hik].
    + destruct (H2 i) as [j [Hjv Ej]]; [lia|].
      exists j. split; [lia|].
      rewrite rv_Znth_vfmax by lia.
      rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      rewrite (Znth_sublist0 0 i k A) in Ej by lia.
      destruct (Z.ltb_spec j r) as [Hjr|Hjr]; [|exact Ej].
      destruct (H1 j) as [i' [Hi' Ei']]; [lia|].
      rewrite HPk in Hi'.
      assert (Hv : isnanb (Znth j V 0) = false).
      { rewrite Ei'. rewrite (Znth_sublist0 0 i' k A) by lia. apply Hnn. lia. }
      assert (Hw : isnanb (Znth j W 0) = false).
      { rewrite HW by lia. apply Hnn. lia. }
      rewrite (rvv_fmax_nn _ _ Hv Hw). rewrite key_kmax. lia.
    + exists (i - k). split; [lia|].
      rewrite rv_Znth_vfmax by lia.
      destruct (Z.ltb_spec (i - k) r) as [Hjr|Hjr]; [|lia].
      rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      assert (Hw : isnanb (Znth (i - k) W 0) = false).
      { rewrite HW by lia. apply Hnn. lia. }
      assert (Hv : isnanb (Znth (i - k) V 0) = false).
      { destruct (H1 (i - k)) as [i' [Hi' Ei']]; [lia|].
        rewrite HPk in Hi'. rewrite Ei'. rewrite (Znth_sublist0 0 i' k A) by lia. apply Hnn. lia. }
      rewrite (rvv_fmax_nn _ _ Hv Hw). rewrite key_kmax.
      rewrite HW by lia. replace (k + (i - k)) with i by lia. lia.
Qed.

(* ---- vsetvl / room ---- *)
Lemma rv_room_init : forall N avl vl, 0 <= avl -> vsetvl_rel N avl vl -> vl_room N (avl - vl) vl.
Proof. intros N avl vl H0 H1. unfold vsetvl_rel in H1. unfold vl_room. lia. Qed.

Lemma rv_room_step : forall N b v0 r, vl_room N b v0 -> 1 <= r -> vl_room N (b - r) v0.
Proof. intros N b v0 r H Hr. unfold vl_room in *. lia. Qed.

Lemma rv_room_le : forall N b v0 r, vl_room N b v0 -> r <= b -> r <= N -> r <= v0.
Proof. intros N b v0 r H Hb Hn. unfold vl_room in *. lia. Qed.

(* ---- sublist arithmetic ---- *)
Lemma rv_sub_sub : forall (l : list Z) a b c d,
  0 <= a <= b -> 0 <= c -> b + c <= d -> d <= Zlength l ->
  sublist a b (sublist c d l) = sublist (a + c) (b + c) l.
Proof.
  intros l a b c d Ha Hc Hbc Hd.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by (try rewrite Zlength_sublist; lia).
    rewrite !Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.

Lemma rv_sublist_end : forall (A : list Z) n, Zlength A = n -> sublist n n A = nil.
Proof.
  intros A n H. pose proof (Zlength_nonneg A).
  assert (HL : Zlength (sublist n n A) = 0) by (rewrite Zlength_sublist by lia; lia).
  destruct (sublist n n A) as [|x t] eqn:E; [reflexivity|].
  rewrite Zlength_cons in HL. pose proof (Zlength_nonneg t). lia.
Qed.

(* ---- the final reduction ---- *)
Lemma rv_fold_rvv : forall (Ls : list Z) init,
  isnanb init = false -> (forall i, 0 <= i < Zlength Ls -> isnanb (Znth i Ls 0) = false) ->
  fold_left rvv_fmax Ls init = rmax_fold init Ls.
Proof.
  induction Ls as [|x t IH]; intros init Hi HL; cbn [fold_left].
  - reflexivity.
  - assert (Hx : isnanb x = false) by (specialize (HL 0); rewrite Znth0_cons in HL; apply HL; rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia).
    rewrite rmax_fold_cons. rewrite (rvv_fmax_nn _ _ Hi Hx).
    apply IH.
    + apply isnanb_kmax; assumption.
    + intros i Hr. specialize (HL (i + 1)). rewrite Znth_cons in HL by lia.
      replace (i + 1 - 1) with i in HL by lia. apply HL. rewrite Zlength_cons. lia.
Qed.

Lemma rv_mx_fold : forall (P V : list Z) vl init,
  0 <= vl <= Zlength V -> mx_inv P vl V ->
  inrange init -> isnanb init = false ->
  (forall i, 0 <= i < Zlength P -> inrange (Znth i P 0) /\ isnanb (Znth i P 0) = false) ->
  fold_left rvv_fmax (sublist 0 vl V) init = rmax_fold init P.
Proof.
  intros P V vl init Hvl [H1 H2] Hin Hnn HP.
  assert (HS : Zlength (sublist 0 vl V) = vl) by (rewrite Zlength_sublist by lia; lia).
  assert (HV : forall j, 0 <= j < vl -> inrange (Znth j V 0) /\ isnanb (Znth j V 0) = false).
  { intros j Hj. destruct (H1 j Hj) as [i [Hi Ei]]. rewrite Ei. apply HP. exact Hi. }
  rewrite rv_fold_rvv; [|exact Hnn|].
  2: { intros j Hj. rewrite HS in Hj. rewrite (Znth_sublist0 0 j vl V) by lia. apply HV. lia. }
  assert (Hr1 : inrange (rmax_fold init (sublist 0 vl V))).
  { destruct (fold_cases (sublist 0 vl V) init) as [E | [j [Hj E]]]; rewrite E; [exact Hin|].
    rewrite HS in Hj. rewrite (Znth_sublist0 0 j vl V) by lia. apply HV. lia. }
  assert (Hr2 : inrange (rmax_fold init P)).
  { destruct (fold_cases P init) as [E | [j [Hj E]]]; rewrite E; [exact Hin|]. apply HP. exact Hj. }
  apply key_inj; [exact Hr1 | exact Hr2 |].
  apply Z.le_antisymm.
  - destruct (fold_cases (sublist 0 vl V) init) as [E | [j [Hj E]]].
    + rewrite E. apply fold_ge_init.
    + rewrite E. rewrite HS in Hj. rewrite (Znth_sublist0 0 j vl V) by lia.
      destruct (H1 j) as [i [Hi Ei]]; [lia|].
      rewrite Ei. apply fold_ge_elem. exact Hi.
  - destruct (fold_cases P init) as [E | [i [Hi E]]].
    + rewrite E. apply fold_ge_init.
    + rewrite E. destruct (H2 i Hi) as [j [Hj Ej]].
      eapply Z.le_trans; [exact Ej|].
      rewrite <- (Znth_sublist0 0 j vl V) by lia.
      apply fold_ge_elem. rewrite HS. lia.
Qed.

(* ---- polymorphic sublist arithmetic (used on fp32 lists) ---- *)
Lemma rv_sub_subP : forall {T : Type} (d : T) (l : list T) a b c e,
  0 <= a <= b -> 0 <= c -> b + c <= e -> e <= Zlength l ->
  sublist a b (sublist c e l) = sublist (a + c) (b + c) l.
Proof.
  intros T d l a b c e Ha Hc Hbc He.
  apply (proj2 (list_eq_ext _ _ d)). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by (try rewrite Zlength_sublist; lia).
    rewrite !Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.

Lemma rv_chunkP : forall {T : Type} (d : T) (A : list T) bp k r,
  0 <= k -> 0 <= r -> k + r <= bp -> Zlength A = bp ->
  sublist 0 k A ++ sublist 0 r (sublist k bp A) = sublist 0 (k + r) A.
Proof.
  intros T d A bp k r Hk Hr Hkr HA.
  rewrite (rv_sub_subP d A 0 r k bp) by lia.
  rewrite (sublist_split 0 (k + r) k A) by lia.
  replace (0 + k) with k by lia.
  replace (r + k) with (k + r) by lia.
  reflexivity.
Qed.
