(* helpers shared by the cross-check files of W09 / W10 / W06rvv (copied into each directory as XCHelp.v) *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Znth_Zlength_ge : forall (l : list Z) i d, Zlength l <= i -> 0 <= i -> Znth i l d = d.
Proof.
  intros l i d H H0. unfold Znth. apply nth_overflow. rewrite Zlength_correct in H. lia.
Qed.

(* two lists of Z with the same length and the same entries are equal *)
Lemma list_ext : forall (a b : list Z),
  Zlength a = Zlength b -> (forall i, 0 <= i < Zlength a -> Znth i a 0 = Znth i b 0) -> a = b.
Proof.
  intros a b Hl H. apply (nth_ext a b 0 0).
  - rewrite !Zlength_correct in Hl. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H.
    apply H. rewrite Zlength_correct. lia.
Qed.

Lemma Znth_map_Z : forall (f : Z -> Z) (l : list Z) i d d',
  0 <= i < Zlength l -> Znth i (map f l) d' = f (Znth i l d).
Proof.
  intros f l i d d' H. unfold Znth.
  rewrite (nth_indep (map f l) d' (f d)).
  - apply map_nth.
  - rewrite length_map. rewrite Zlength_correct in H. lia.
Qed.

Lemma Zlength_map_Z : forall (f : Z -> Z) (l : list Z), Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Znth_sublist0_Z : forall (l : list Z) vl i, 0 <= vl -> 0 <= i < vl -> Znth i (sublist 0 vl l) 0 = Znth i l 0.
Proof.
  intros l vl i H1 H2. unfold sublist, Znth.
  change (Z.to_nat 0) with 0%nat. rewrite skipn_O. rewrite nth_firstn; [reflexivity | lia].
Qed.

Lemma Zlength_sublist0_Z : forall (l : list Z) vl, 0 <= vl <= Zlength l -> Zlength (sublist 0 vl l) = vl.
Proof.
  intros l vl H. unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite skipn_O.
  rewrite Zlength_correct, length_firstn. rewrite Zlength_correct in H. lia.
Qed.

(* ---- polymorphic versions (lists of fp32 etc.) ---- *)
Lemma list_extA : forall {A : Type} (d : A) (a b : list A),
  Zlength a = Zlength b -> (forall i, 0 <= i < Zlength a -> Znth i a d = Znth i b d) -> a = b.
Proof.
  intros A d a b Hl H. apply (nth_ext a b d d).
  - rewrite !Zlength_correct in Hl. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H.
    apply H. rewrite Zlength_correct. lia.
Qed.

Lemma Znth_mapA : forall {A B : Type} (f : A -> B) (l : list A) i d d',
  0 <= i < Zlength l -> Znth i (map f l) d' = f (Znth i l d).
Proof.
  intros A B f l i d d' H. unfold Znth.
  rewrite (nth_indep (map f l) d' (f d)).
  - apply map_nth.
  - rewrite length_map. rewrite Zlength_correct in H. lia.
Qed.

Lemma Zlength_mapA : forall {A B : Type} (f : A -> B) (l : list A), Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Znth_sublist0A : forall {A : Type} (l : list A) vl i d, 0 <= vl -> 0 <= i < vl -> Znth i (sublist 0 vl l) d = Znth i l d.
Proof.
  intros A l vl i d H1 H2. unfold sublist, Znth.
  change (Z.to_nat 0) with 0%nat. rewrite skipn_O. rewrite nth_firstn; [reflexivity | lia].
Qed.

Lemma Zlength_sublist0A : forall {A : Type} (l : list A) vl, 0 <= vl <= Zlength l -> Zlength (sublist 0 vl l) = vl.
Proof.
  intros A l vl H. unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite skipn_O.
  rewrite Zlength_correct, length_firstn. rewrite Zlength_correct in H. lia.
Qed.
