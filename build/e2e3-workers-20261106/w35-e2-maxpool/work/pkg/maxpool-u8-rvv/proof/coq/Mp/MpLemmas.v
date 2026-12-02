(* MpLemmas: structural lemmas of the maxpool model (lists, writes, pass/pixel state). Pure Coq, no axioms. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel MpModel2.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ mp_gen *)
Lemma mp_gen_length : forall n f, 0 <= n -> Zlength (mp_gen n f) = n.
Proof.
  intros n f H. unfold mp_gen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma mp_gen_nth : forall n f k d, 0 <= k < n -> Znth k (mp_gen n f) d = f k.
Proof.
  intros n f k d H. unfold mp_gen, Znth.
  assert (Hl : (Z.to_nat k < length (map f (Zseq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (f 0) Hl).
  rewrite (map_nth f (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat k)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

(* ------------------------------------------------------------------ list extensionality helper *)
Lemma mp_list_ext : forall (l1 l2 : list Z),
  Zlength l1 = Zlength l2 -> (forall i, 0 <= i < Zlength l1 -> Znth i l1 0 = Znth i l2 0) -> l1 = l2.
Proof.
  intros l1 l2 H1 H2. apply list_eq_ext with (d := 0). split; assumption.
Qed.

Lemma mp_gen_ext : forall n f g, (forall k, 0 <= k < n -> f k = g k) -> mp_gen n f = mp_gen n g.
Proof.
  intros n f g H. destruct (Z_le_dec 0 n) as [Hn|Hn].
  - apply mp_list_ext; [rewrite !mp_gen_length; lia|].
    intros k Hk. rewrite mp_gen_length in Hk by lia. rewrite !mp_gen_nth by lia. apply H. lia.
  - unfold mp_gen. replace (Z.to_nat n) with O by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ mp_write *)
Lemma mp_write_length : forall A off R, 0 <= off -> off + Zlength R <= Zlength A ->
  Zlength (mp_write A off R) = Zlength A.
Proof.
  intros A off R H1 H2. unfold mp_write.
  pose proof (Zlength_nonneg R).
  rewrite !Zlength_app, !Zlength_sublist by lia. lia.
Qed.

Lemma mp_write_nth : forall A off R k, 0 <= off -> off + Zlength R <= Zlength A -> 0 <= k < Zlength A ->
  Znth k (mp_write A off R) 0 =
    if k <? off then Znth k A 0 else if k <? off + Zlength R then Znth (k - off) R 0 else Znth k A 0.
Proof.
  intros A off R k H1 H2 H3. unfold mp_write.
  pose proof (Zlength_nonneg R).
  destruct (Z.ltb_spec k off).
  - rewrite app_Znth1 by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia. f_equal. lia.
  - rewrite app_Znth2 by (rewrite Zlength_sublist; lia).
    rewrite Zlength_sublist by lia.
    destruct (Z.ltb_spec k (off + Zlength R)).
    + rewrite app_Znth1 by lia. f_equal. lia.
    + rewrite app_Znth2 by lia.
      rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma mp_write_nil : forall A off, 0 <= off <= Zlength A -> mp_write A off [] = A.
Proof.
  intros A off H. unfold mp_write. rewrite Zlength_nil, Z.add_0_r. simpl.
  rewrite <- sublist_split by lia. apply sublist_self. reflexivity.
Qed.

(* writing twice at the same place keeps only the second write *)
Lemma mp_write_write : forall A off R1 R2, 0 <= off -> off + Zlength R1 <= Zlength A -> Zlength R1 = Zlength R2 ->
  mp_write (mp_write A off R1) off R2 = mp_write A off R2.
Proof.
  intros A off R1 R2 H1 H2 H3.
  pose proof (Zlength_nonneg R1).
  assert (HL1 : Zlength (mp_write A off R1) = Zlength A) by (apply mp_write_length; lia).
  assert (HL2 : Zlength (mp_write A off R2) = Zlength A) by (apply mp_write_length; lia).
  assert (HL3 : Zlength (mp_write (mp_write A off R1) off R2) = Zlength A) by (rewrite mp_write_length; lia).
  apply mp_list_ext; [rewrite HL3, HL2; reflexivity|].
  intros k Hk. rewrite HL3 in Hk.
  rewrite mp_write_nth by (try rewrite HL1; lia).
  rewrite (mp_write_nth A off R2 k) by lia.
  destruct (Z.ltb_spec k off).
  - rewrite mp_write_nth by lia. destruct (Z.ltb_spec k off); [reflexivity | lia].
  - destruct (Z.ltb_spec k (off + Zlength R2)); [reflexivity|].
    rewrite mp_write_nth by lia.
    destruct (Z.ltb_spec k off); [lia|]. destruct (Z.ltb_spec k (off + Zlength R1)); [lia|]. reflexivity.
Qed.
