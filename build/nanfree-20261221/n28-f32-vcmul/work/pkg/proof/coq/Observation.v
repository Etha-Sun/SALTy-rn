From Coq Require Import ZArith List Lia Reals.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From Flocq.Core Require Import Core.
From VektoRvv Require Import RvvModel RvvNan.
From C28 Require Import Model.
Local Open Scope Z_scope.

Definition observed (a b : fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).
Lemma self_nonnan_eq : forall x, Binary.is_nan 24 128 x = false -> fp32_eq x x.
Proof.
 intros x H. destruct x as [s|s|s p h|s m e h];
 try discriminate; try (destruct s; reflexivity).
 unfold fp32_eq,fp32_compare. rewrite Binary.Bcompare_correct by reflexivity.
 rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.

Definition outputs_related (n : Z) (A B : list fp32) : Prop :=
  Zlength A = n /\ Zlength B = n /\
  forall j, 0 <= j < n -> observed (Znth j A (of32 0)) (Znth j B (of32 0)).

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
Lemma observed_self : forall x, observed x x.
Proof. intros x. destruct(Binary.is_nan 24 128 x)eqn:H.
 - right;split;exact H.
 - left;apply self_nonnan_eq;exact H.
Qed.
Lemma outputs_related_self : forall n X, Zlength X=n -> outputs_related n X X.
Proof. intros;repeat split;auto;intros;apply observed_self. Qed.

(* nan_eqv on bit patterns (bit-identical, or both NaN) implies the observation relation. *)
Lemma nan_eqv_observed : forall x y, nan_eqv (bits32 x) (bits32 y) -> observed x y.
Proof.
 intros x y [H|[Hx Hy]].
 - rewrite <- (of32_bits32 x), <- (of32_bits32 y), H. apply observed_self.
 - right. split;[apply isnan32_fp32_isNaN;exact Hx|apply isnan32_fp32_isNaN;exact Hy].
Qed.
Lemma fp_eqv_outputs_related : forall n A B, Zlength A = n -> fp_eqv A B -> outputs_related n A B.
Proof.
 intros n A B HA [HL HP]. repeat split;[exact HA|lia|].
 intros j Hj. apply nan_eqv_observed. apply HP. lia.
Qed.
Print Assumptions nan_eqv_observed.
Print Assumptions fp_eqv_outputs_related.
Lemma cm_fp_eqv_related : forall m n X Y L, 0<=n ->
 fp_eqv L (cm_piece m 0 n n X Y) -> outputs_related n L (cm_piece m 0 n n X Y).
Proof.
 intros m n X Y L Hn H. apply fp_eqv_outputs_related;[|exact H].
 destruct H as [H _]. rewrite H. apply cm_piece_length. exact Hn.
Qed.
Print Assumptions cm_fp_eqv_related.
