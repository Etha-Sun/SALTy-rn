From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
Import ListNotations.
Local Open Scope Z_scope.
Definition lrelu_lane (c x: fp32) : fp32 :=
  of32 (if sign32 (bits32 x) then rv_fmul (bits32 x) (bits32 c) else bits32 x).
Definition lrelu_values (c:fp32) (X:list fp32) : list fp32 := map (lrelu_lane c) X.

(* NEON-side result of the first n lanes: the RVV value in every lane up to nan_eqv
   (equal bits, or both NaN; NaN payload and sign are not distinguished).  The select
   keeps the unselected input x bit-for-bit, so only the multiplied lanes can differ. *)
Definition lrelu_related (n:Z) (c:fp32) (X L:list fp32) : Prop :=
  Zlength L = n /\ forall j, 0 <= j < n ->
    nan_eqv (bits32 (Znth j L (of32 0))) (bits32 (lrelu_lane c (Znth j X (of32 0)))).

Lemma lrelu_values_app : forall c A B,
  lrelu_values c (A++B) = lrelu_values c A ++ lrelu_values c B.
Proof. intros. apply map_app. Qed.

Lemma lrelu_values_length : forall c X, Zlength (lrelu_values c X) = Zlength X.
Proof. intros. unfold lrelu_values. rewrite !Zlength_correct, map_length. reflexivity. Qed.

Lemma lrelu_related_zero : forall c X, lrelu_related 0 c X nil.
Proof. intros. split; [reflexivity|]. intros j Hj. lia. Qed.

Lemma lrelu_related_prefix : forall k m c X L,
  0 <= m <= k -> lrelu_related k c X L -> lrelu_related m c X (sublist 0 m L).
Proof.
  intros k m c X L Hm [HL HP]. split.
  - rewrite Zlength_sublist; lia.
  - intros j Hj. rewrite Znth_sublist by lia. replace (j+0) with j by lia.
    apply HP. lia.
Qed.
