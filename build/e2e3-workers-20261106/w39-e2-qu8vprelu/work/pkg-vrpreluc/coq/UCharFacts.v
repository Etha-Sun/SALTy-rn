(* Facts about UCharArray used by the bridge strategies: every element of a uchar array is a byte. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require AUXLib.MonotonicList.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Definition uint8_list (l : list Z) : Prop := Forall (fun x => 0 <= x <= 255) l.

Lemma uchar_seg_range : forall l p lo hi,
  UCharArray.seg p lo hi l |-- “ uint8_list l ”.
Proof.
  induction l; intros; unfold UCharArray.seg; simpl.
  - entailer!. constructor.
  - sep_apply (store_uchar_range (p + lo * 1) a).
    Intros.
    pose proof (IHl p (lo + 1) hi) as HI.
    unfold UCharArray.seg in HI; simpl in HI.
    sep_apply HI.
    Intros.
    entailer!.
    constructor; [ | assumption ].
    unfold Byte.max_unsigned in *. simpl in *. lia.
Qed.

Lemma uchar_full_range : forall p n l, UCharArray.full p n l |-- “ uint8_list l ”.
Proof.
  intros. sep_apply UCharArray.full_to_seg. apply uchar_seg_range.
Qed.

Lemma uint8_list_nth : forall l j, uint8_list l -> 0 <= j < Zlength l -> 0 <= Znth j l 0 <= 255.
Proof.
  intros l j H Hj. unfold uint8_list in H.
  exact (proj1 (AUXLib.MonotonicList.Forall_Znth (fun a => 0 <= a <= 255) 0 l) H j Hj).
Qed.

Lemma sublist_sublist_gen : forall (X : list Z) a b r s,
  0 <= a -> 0 <= r -> r <= s -> s <= b - a -> b <= Zlength X ->
  sublist r s (sublist a b X) = sublist (a + r) (a + s) X.
Proof.
  intros X a b r s Ha Hr Hrs Hs Hb.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intro i. rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). intro Hi.
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.

Lemma uint8_sublist : forall (LL : list Z) lo hi, uint8_list LL -> uint8_list (sublist lo hi LL).
Proof.
  intros LL lo hi H. unfold uint8_list, sublist in *.
  rewrite <- (firstn_skipn (Z.to_nat hi) LL) in H. apply Forall_app in H. destruct H as [H _].
  rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) LL)) in H. apply Forall_app in H. destruct H as [_ H].
  exact H.
Qed.
