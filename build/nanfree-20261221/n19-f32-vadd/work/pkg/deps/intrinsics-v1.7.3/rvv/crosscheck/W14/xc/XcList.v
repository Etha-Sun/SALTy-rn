(* Generic list / lane lemmas shared by the cross-check files of worker A (W04, W17, W14).  Copied verbatim into each directory.
   Not a cross-check lemma itself: nothing here is named xc_*.  No axioms. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Zlength_map' : forall (f : Z -> Z) l, Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma list_ext_Znth : forall (l1 l2 : list Z), Zlength l1 = Zlength l2 ->
  (forall i, 0 <= i < Zlength l1 -> Znth i l1 0 = Znth i l2 0) -> l1 = l2.
Proof.
  intros l1 l2 HL H. apply (nth_ext l1 l2 0 0).
  - rewrite !Zlength_correct in HL. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H.
    apply H. rewrite Zlength_correct. lia.
Qed.

Lemma Znth_map_c : forall (c : Z -> Z) l i, c 0 = 0 -> Znth i (map c l) 0 = c (Znth i l 0).
Proof.
  intros c l i Hc. unfold Znth.
  rewrite <- Hc at 1. rewrite (map_nth c l 0 (Z.to_nat i)). reflexivity.
Qed.

Lemma Znth_sublist_ge : forall (l : list Z) lo hi i, 0 <= lo -> 0 <= i -> i < hi - lo ->
  Znth i (sublist lo hi l) 0 = Znth (i + lo) l 0.
Proof.
  intros l lo hi i Hlo Hi Hlt. unfold Znth, sublist.
  rewrite List.nth_skipn, List.nth_firstn.
  assert (Hb : (Z.to_nat lo + Z.to_nat i <? Z.to_nat hi)%nat = true) by (apply Nat.ltb_lt; lia).
  rewrite Hb. f_equal. lia.
Qed.

Lemma Zlength_sublist_in : forall (l : list Z) lo hi, 0 <= lo <= hi -> hi <= Zlength l ->
  Zlength (sublist lo hi l) = hi - lo.
Proof.
  intros l lo hi [H1 H2] H3. unfold sublist. rewrite Zlength_correct, length_skipn, length_firstn.
  rewrite Zlength_correct in H3. lia.
Qed.

Lemma sublist_map_c : forall (c : Z -> Z) l lo hi, sublist lo hi (map c l) = map c (sublist lo hi l).
Proof. intros. unfold sublist. rewrite firstn_map, skipn_map. reflexivity. Qed.

Lemma vgen_ext : forall {A : Type} n (f g : Z -> A), (forall j, 0 <= j < n -> f j = g j) -> vgen n f = vgen n g.
Proof.
  intros A n f g H. unfold vgen. apply map_ext_in. intros j Hj.
  assert (Hin : forall len s j, In j (Zseq s len) -> s <= j < s + Z.of_nat len).
  { induction len as [|len IH]; intros s j0 Hin; simpl in Hin; [contradiction|].
    destruct Hin as [E|Hin]; [subst; lia|]. apply IH in Hin. lia. }
  apply Hin in Hj. apply H. lia.
Qed.

(* the vgen of the W14 package (map Z.of_nat (seq 0 n)) is the library's Zseq form *)
Lemma map_of_nat_seq : forall n s, map Z.of_nat (seq s n) = Zseq (Z.of_nat s) n.
Proof.
  induction n as [|n IH]; intros s; simpl; [reflexivity|].
  rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma Forall_Znth_P : forall (P : Z -> Prop) l i, P 0 -> Forall P l -> P (Znth i l 0).
Proof.
  intros P l i H0 H. unfold Znth. destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [Hl|Hl].
  - apply Forall_nth; [exact H | lia].
  - rewrite nth_overflow by lia. exact H0.
Qed.

(* package-style tail-undisturbed recursion (the shape of W04/W17 vmax_tu_list), generic in the lane operation *)
Fixpoint ptu (g : Z -> Z -> Z) (vl : Z) (M Y : list Z) : list Z :=
  match M with
  | nil => nil
  | m :: M' => (if Z_lt_dec 0 vl then g m (hd 0 Y) else m) :: ptu g (vl - 1) M' (tl Y)
  end.

Lemma Zlength_ptu : forall g M vl Y, Zlength (ptu g vl M Y) = Zlength M.
Proof.
  intros g M. induction M as [|m M IH]; intros; simpl; [reflexivity|].
  rewrite !Zlength_cons, IH. reflexivity.
Qed.

Lemma Znth_ptu : forall g M vl Y i, 0 <= i < Zlength M ->
  Znth i (ptu g vl M Y) 0 = if i <? vl then g (Znth i M 0) (Znth i Y 0) else Znth i M 0.
Proof.
  intros g M. induction M as [|m M IH]; intros vl Y i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - simpl. rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + unfold Znth; simpl. destruct Y as [|y Y]; simpl.
      * destruct (Z_lt_dec 0 vl) as [H|H]; [destruct (0 <? vl) eqn:E|destruct (0 <? vl) eqn:E];
          try reflexivity; try (apply Z.ltb_lt in E; lia); try (apply Z.ltb_ge in E; lia).
      * destruct (Z_lt_dec 0 vl) as [H|H]; [destruct (0 <? vl) eqn:E|destruct (0 <? vl) eqn:E];
          try reflexivity; try (apply Z.ltb_lt in E; lia); try (apply Z.ltb_ge in E; lia).
    + assert (Hpos : 0 < i) by lia.
      replace i with (Z.succ (i - 1)) at 1 by lia. unfold Znth.
      rewrite Z2Nat.inj_succ by lia. simpl.
      pose proof (IH (vl - 1) (tl Y) (i - 1) ltac:(lia)) as IH'. unfold Znth in IH'.
      rewrite IH'.
      assert (Hy : nth (Z.to_nat (i - 1)) (tl Y) 0 = nth (Z.to_nat i) Y 0).
      { replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. destruct Y; simpl; [destruct (Z.to_nat (i - 1)); reflexivity|reflexivity]. }
      rewrite Hy.
      replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. simpl.
      destruct (i - 1 <? vl - 1) eqn:E1; destruct (i <? vl) eqn:E2; try reflexivity;
        try (apply Z.ltb_lt in E1; apply Z.ltb_ge in E2; lia); try (apply Z.ltb_ge in E1; apply Z.ltb_lt in E2; lia).
Qed.

(* library tail-undisturbed list = cell-mapped package list *)
Lemma tu_cells : forall (g f : Z -> Z -> Z) (c : Z -> Z) (P : Z -> Prop),
  c 0 = 0 -> P 0 -> (forall x y, P x -> P y -> f (c x) (c y) = c (g x y)) ->
  forall vl M Y, Forall P M -> Forall P Y -> vtu2 f vl (map c M) (map c Y) = map c (ptu g vl M Y).
Proof.
  intros g f c P Hc HP0 Hg vl M Y HM HY. apply list_ext_Znth.
  - rewrite Zlength_vtu2, !Zlength_map', Zlength_ptu. reflexivity.
  - intros i Hi. rewrite Zlength_vtu2, Zlength_map' in Hi.
    unfold vtu2. rewrite Zlength_map'. rewrite Znth_vgen by lia.
    rewrite (Znth_map_c c (ptu g vl M Y) i Hc), Znth_ptu by lia.
    rewrite !(Znth_map_c c _ _ Hc).
    destruct (i <? vl) eqn:E; [|reflexivity].
    apply Hg; apply Forall_Znth_P; assumption.
Qed.

(* fold of the lane operation over cells = cell of the package fold *)
Lemma fold_cells : forall (g f : Z -> Z -> Z) (c : Z -> Z) (P : Z -> Prop),
  (forall x y, P x -> P y -> P (g x y)) -> (forall x y, P x -> P y -> f (c x) (c y) = c (g x y)) ->
  forall l acc, P acc -> Forall P l -> fold_left f (map c l) (c acc) = c (fold_left g l acc).
Proof.
  intros g f c P HPg Hg. induction l as [|x l IH]; intros acc Hacc Hl; simpl; [reflexivity|].
  inversion Hl; subst. rewrite (Hg acc x Hacc H1). apply IH; auto.
Qed.

Lemma Forall_sublist : forall (P : Z -> Prop) l lo hi, Forall P l -> Forall P (sublist lo hi l).
Proof.
  intros P l lo hi H. unfold sublist.
  assert (H1 : Forall P (firstn (Z.to_nat hi) l)).
  { rewrite <- (firstn_skipn (Z.to_nat hi) l) in H. apply Forall_app in H. tauto. }
  rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) l)) in H1. apply Forall_app in H1. tauto.
Qed.

Lemma sublist_sublist0 : forall (L : list Z) k vl, 0 <= k -> 0 <= vl -> k + vl <= Zlength L ->
  sublist 0 vl (sublist k (Zlength L) L) = sublist k (k + vl) L.
Proof.
  intros L k vl Hk Hv Hl. apply list_ext_Znth.
  - assert (Hs : Zlength (sublist k (Zlength L) L) = Zlength L - k) by (apply Zlength_sublist_in; lia).
    rewrite (Zlength_sublist_in (sublist k (Zlength L) L) 0 vl) by lia.
    rewrite (Zlength_sublist_in L k (k + vl)) by lia. lia.
  - assert (Hs0 : Zlength (sublist k (Zlength L) L) = Zlength L - k) by (apply Zlength_sublist_in; lia).
    intros i Hi. rewrite (Zlength_sublist_in (sublist k (Zlength L) L) 0 vl) in Hi by lia.
    assert (Hs : Zlength (sublist k (Zlength L) L) = Zlength L - k) by (apply Zlength_sublist_in; lia).
    rewrite Znth_sublist_ge by lia. rewrite Znth_sublist_ge by lia.
    rewrite Znth_sublist_ge by lia. f_equal. lia.
Qed.
