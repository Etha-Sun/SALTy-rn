From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C14 Require Import RvvLane NeonLane LaneBridge.
Local Open Scope Z_scope.

Definition outputs_related (n : Z) (A B : list fp32) : Prop :=
  Zlength A = n /\ Zlength B = n /\
  forall j, 0 <= j < n -> observed (Znth j A (of32 0)) (Znth j B (of32 0)).

Theorem neon_rvv_outputs_related : forall n X Y,
  0 <= n -> neon_values n X Y -> outputs_related n Y (rnd_rvv_values n X).
Proof.
  intros n X Y Hn [HY HV]. repeat split; try assumption.
  - apply rnd_values_length. assumption.
  - intros j Hj. destruct (HV j Hj) as [sw Hsw].
    change (Znth j Y (of32 0) = of32 (NeonLane.neon_lane sw (bits32 (Znth j X (of32 0))))) in Hsw.
    rewrite Hsw.
    unfold rnd_rvv_values. rewrite Znth_vgen by assumption.
    apply all_binary32_lane_equivalence.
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
