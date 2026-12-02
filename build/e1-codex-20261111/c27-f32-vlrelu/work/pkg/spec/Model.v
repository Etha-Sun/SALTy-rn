From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition lrelu_lane (c x: fp32) : fp32 :=
  of32 (if sign32 (bits32 x) then rv_fmul (bits32 x) (bits32 c) else bits32 x).
Definition lrelu_values (c:fp32) (X:list fp32) : list fp32 := map (lrelu_lane c) X.

(* C-017b for active input lanes and their computed products. *)
Definition lrelu_ok (n:Z) (c:fp32) (X:list fp32) : Prop :=
  Zlength X = n /\ isnan32 (bits32 c) = false /\
  forall j, 0 <= j < n ->
    isnan32 (bits32 (Znth j X (of32 0))) = false /\
    isnan32 (bits32 (fp32_mul (Znth j X (of32 0)) c)) = false.

Lemma lrelu_values_app : forall c A B,
  lrelu_values c (A++B) = lrelu_values c A ++ lrelu_values c B.
Proof. intros. apply map_app. Qed.

Lemma lrelu_values_length : forall c X, Zlength (lrelu_values c X) = Zlength X.
Proof. intros. unfold lrelu_values. rewrite !Zlength_correct, map_length. reflexivity. Qed.
