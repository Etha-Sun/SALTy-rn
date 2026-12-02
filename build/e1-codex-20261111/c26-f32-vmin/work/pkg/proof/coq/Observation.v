From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C26 Require Import RvvLane KernelModel.
From Flocq.Core Require Import Core.
Definition observed (a b : fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).
Lemma self_nonnan_eq : forall x, Binary.is_nan 24 128 x = false -> fp32_eq x x.
Proof.
 intros x H;destruct x as [s|s|s p h|s m e h].
 - destruct s;reflexivity.
 - destruct s;reflexivity.
 - discriminate.
 - unfold fp32_eq,fp32_compare. rewrite Binary.Bcompare_correct by reflexivity.
   rewrite Rcompare_Eq by reflexivity;reflexivity.
Qed.
Lemma observed_self : forall x, observed x x.
Proof. intro x;unfold observed;destruct (Binary.is_nan 24 128 x) eqn:E.
 right;split;exact E. left;apply self_nonnan_eq;exact E. Qed.
Local Open Scope Z_scope.

Definition outputs_related (n : Z) (A B : list fp32) : Prop :=
  Zlength A = n /\ Zlength B = n /\
  forall j, 0 <= j < n -> observed (Znth j A (of32 0)) (Znth j B (of32 0)).

Theorem neon_rvv_outputs_related : forall n X Y,
 0<=n -> n<=Zlength X -> n<=Zlength Y -> no_nan X -> no_nan Y ->
 outputs_related n (neon_min_values 1 n X Y) (min_values n X Y).
Proof.
 intros n X Y Hn HX HY NX NY.
 change (min_values n X Y) with (neon_min_values 0 n X Y).
 rewrite neon_min_values_cross_isa by assumption.
 repeat split;try (apply neon_min_values_length;assumption).
 intros;apply observed_self.
Qed.

Lemma nan_self_ne : forall x, fp32_isNaN x -> fp32_ne x x.
Proof.
  intros x H. destruct x; try discriminate.
Qed.

Lemma observed_comparator : forall x y,
  observed x y -> fp32_eq x y \/ (fp32_ne x x /\ fp32_ne y y).
Proof.
  intros x y [H|[Hx Hy]]; [left; assumption | right; split; apply nan_self_ne; assumption].
Qed.

Definition prefix_related (n : Z) (X Y : list fp32) : Prop :=
  forall j, 0 <= j < n -> observed (Znth j X (of32 0)) (Znth j Y (of32 0)).
Definition comparison_result (n : Z) (X Y : list fp32) (r : Z) : Prop :=
  (r=1 /\ outputs_related n X Y) \/
  (r=0 /\ exists j, 0 <= j < n /\ ~observed (Znth j X (of32 0)) (Znth j Y (of32 0))).

Lemma self_ne_nan : forall x, fp32_ne x x -> fp32_isNaN x.
Proof.
  intros x H. unfold fp32_isNaN. destruct (Binary.is_nan 24 128 x) eqn:E; [reflexivity|].
  exfalso. apply H. apply self_nonnan_eq. assumption.
Qed.
Lemma comparator_observed : forall x y,
  fp32_eq x y \/ (fp32_ne x x /\ fp32_ne y y) -> observed x y.
Proof.
  intros x y [H|[Hx Hy]]; [left; assumption|right; split; apply self_ne_nan; assumption].
Qed.
Lemma comparison_result_related : forall n X Y r,
  outputs_related n X Y -> comparison_result n X Y r -> r=1.
Proof.
  intros n X Y r [_ [_ HP]] [[Hr _]|[Hr [j [Hj Hbad]]]]; [assumption|].
  exfalso. apply Hbad. apply HP. assumption.
Qed.

Lemma prefix_related_zero : forall X Y, prefix_related 0 X Y.
Proof. intros X Y j Hj. lia. Qed.
Lemma prefix_related_step : forall n i X Y d,
  Zlength X=n -> Zlength Y=n -> 0 <= i < n -> prefix_related i X Y ->
  observed (Znth i X d) (Znth i Y d) -> prefix_related (i+1) X Y.
Proof.
  intros n i X Y d HX HY Hi HP HC j Hj.
  destruct (Z_lt_dec j i); [apply HP; lia|].
  assert (Ej : j=i) by lia. subst j.
  rewrite (Znth_indep X i (of32 0) d) by lia.
  rewrite (Znth_indep Y i (of32 0) d) by lia. exact HC.
Qed.
Lemma bad_observation : forall x y,
  fp32_ne x y -> (fp32_eq x x \/ fp32_eq y y) -> ~ observed x y.
Proof.
  intros x y Hne Hself Ho. apply observed_comparator in Ho.
  unfold fp32_ne in *. tauto.
Qed.
Lemma comparison_result_bad : forall n i X Y d,
  Zlength X=n -> Zlength Y=n -> 0 <= i < n ->
  ~ observed (Znth i X d) (Znth i Y d) -> comparison_result n X Y 0.
Proof.
  intros n i X Y d HX HY Hi HC. right. split; [reflexivity|].
  exists i. split; [assumption|].
  rewrite (Znth_indep X i (of32 0) d) by lia.
  rewrite (Znth_indep Y i (of32 0) d) by lia. assumption.
Qed.
