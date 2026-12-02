From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From VektoRvv Require Import RvvModel.
Require Import QuantizedModel CvtModel Arithmetic NeonArithmetic.
Import ListNotations.
Local Open Scope Z_scope.

Lemma cvt_values_nil : forall izp m ozp, cvt_values izp m ozp [] = [].
Proof. reflexivity. Qed.
Lemma sublist_empty0 : forall {A:Type} (L:list A), sublist 0 0 L = [].
Proof. reflexivity. Qed.
Lemma sublist_complete : forall {A:Type} (L:list A) n,
 Zlength L=n -> sublist 0 n L=L.
Proof.
 intros A L n <-. unfold sublist. simpl. rewrite Zlength_correct, Nat2Z.id. apply firstn_all.
Qed.
Lemma load_window : forall vl W k n,
 0<=vl -> 0<=k -> k+vl<=n ->
 rv_vle_s8_list vl (sublist k n W) = rv_vle_s8_list vl (sublist k (k+vl) W).
Proof.
 intros vl W k n Hv Hk Hn. apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite !Zlength_vle_s8 by lia. reflexivity.
 - intros j Hj. rewrite Zlength_vle_s8 in Hj by lia.
   unfold rv_vle_s8_list. rewrite !Znth_vgen by lia.
   rewrite !Znth_sublist by lia. reflexivity.
Qed.
Lemma values_prefix_extend : forall A izp m ozp k vl,
 0<=k -> 0<=vl -> k+vl<=Zlength A ->
 cvt_values izp m ozp (sublist 0 k A) ++ cvt_values izp m ozp (sublist k (k+vl) A) =
 cvt_values izp m ozp (sublist 0 (k+vl) A).
Proof.
 intros. rewrite <- cvt_values_app. f_equal. symmetry. apply sublist_split; lia.
Qed.
