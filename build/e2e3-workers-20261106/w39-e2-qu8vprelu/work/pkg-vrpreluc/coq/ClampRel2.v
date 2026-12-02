(* continuation of ClampRel: the same-operand relations of x86 max/min and RVV fmax/fmin, then the congruences *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From PreluSpec Require Import FloatComm FloatLane ClampRel.
Local Open Scope Z_scope.

Lemma cmp_some : forall a b : fp32, Binary.is_nan 24 128 a = false -> Binary.is_nan 24 128 b = false ->
  exists c, fp32_compare a b = Some c.
Proof.
  intros a b Na Nb.
  destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; try discriminate Na;
  destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Nb;
  unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare; cbn; try (eexists; reflexivity).
Qed.

Lemma nan_cmp_none_l : forall a b, inr32 a -> R.isnan32 a = true -> fp32_compare (R.of32 a) b = None.
Proof. intros a b Ha Na. apply cmp_nan_l. rewrite <- (isnan_is_nan a Ha). exact Na. Qed.

Lemma nonnan_is_nan : forall a, inr32 a -> R.isnan32 a = false -> Binary.is_nan 24 128 (R.of32 a) = false.
Proof. intros a Ha Na. rewrite <- (isnan_is_nan a Ha). exact Na. Qed.

(* max, same operand *)
Lemma max_XR : forall a b, inr32 a -> inr32 b -> R.isnan32 b = false ->
  zq (X.l_max_ps a b) (R.rv_fmax a b).
Proof.
  intros a b Ha Hb Nb. unfold X.l_max_ps, R.rv_fmax, X.of32, R.of32.
  destruct (R.isnan32 a) eqn:Na.
  - pose proof (nan_cmp_none_l a (fp32_of_bits b) Ha Na) as C. unfold fp32_compare in C. unfold R.of32 in C.
    rewrite C. rewrite Nb. apply zq_refl.
  - rewrite Nb.
    destruct (cmp_some (fp32_of_bits a) (fp32_of_bits b) (nonnan_is_nan a Ha Na) (nonnan_is_nan b Hb Nb)) as [c C].
    unfold fp32_compare in C. rewrite C.
    destruct c.
    + (* Eq *) destruct (R.sign32 a).
      * apply zq_refl.
      * apply zq_sym. apply bits_cmp_eq; assumption || (unfold fp32_compare; exact C).
    + apply zq_refl.
    + apply zq_refl.
Qed.

Lemma min_XR : forall a b, inr32 a -> inr32 b -> R.isnan32 b = false ->
  zq (X.l_min_ps a b) (R.rv_fmin a b).
Proof.
  intros a b Ha Hb Nb. unfold X.l_min_ps, R.rv_fmin, X.of32, R.of32.
  destruct (R.isnan32 a) eqn:Na.
  - pose proof (nan_cmp_none_l a (fp32_of_bits b) Ha Na) as C. unfold fp32_compare in C. unfold R.of32 in C.
    rewrite C. rewrite Nb. apply zq_refl.
  - rewrite Nb.
    destruct (cmp_some (fp32_of_bits a) (fp32_of_bits b) (nonnan_is_nan a Ha Na) (nonnan_is_nan b Hb Nb)) as [c C].
    unfold fp32_compare in C. rewrite C.
    destruct c.
    + (* Eq *) destruct (R.sign32 a).
      * apply zq_sym. apply bits_cmp_eq; assumption || (unfold fp32_compare; exact C).
      * apply zq_refl.
    + apply zq_refl.
    + apply zq_refl.
Qed.

(* the x86 functions only depend on the numeric value of the first operand when it is a zero *)
Lemma xmin_cong : forall a a' b, inr32 a -> inr32 a' -> inr32 b -> zq a a' ->
  zq (X.l_min_ps a b) (X.l_min_ps a' b).
Proof.
  intros a a' b Ha Ha' Hb [E | [Za Za']].
  - subst a'. apply zq_refl.
  - unfold X.l_min_ps, X.of32.
    pose proof (zq_zero_cmp_cong a a' b Ha Ha' Hb Za Za') as C. unfold fp32_compare in C. unfold R.of32 in C.
    rewrite C. destruct (Binary.Bcompare 24 128 (fp32_of_bits a') (fp32_of_bits b)) as [[| |]|];
      first [apply zq_refl | (right; split; assumption)].
Qed.

Lemma max_nan_in : forall a b, inr32 a -> inr32 b -> R.isnan32 b = false ->
  R.isnan32 a = true -> X.l_max_ps a b = b /\ R.rv_fmax a b = b.
Proof.
  intros a b Ha Hb Nb Na. split.
  - unfold X.l_max_ps, X.of32. pose proof (nan_cmp_none_l a (fp32_of_bits b) Ha Na) as C.
    unfold fp32_compare in C. unfold R.of32 in C. rewrite C. reflexivity.
  - unfold R.rv_fmax. rewrite Na, Nb. reflexivity.
Qed.

Lemma max_not_nan : forall a b, inr32 a -> inr32 b -> R.isnan32 b = false ->
  R.isnan32 (X.l_max_ps a b) = false.
Proof.
  intros a b Ha Hb Nb. destruct (R.isnan32 a) eqn:Na.
  - destruct (max_nan_in a b Ha Hb Nb Na) as [E _]. rewrite E. exact Nb.
  - unfold X.l_max_ps, X.of32.
    destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[| |]|]; try exact Nb.
    exact Na.
Qed.

Lemma min_not_nan : forall a b, inr32 a -> inr32 b -> R.isnan32 b = false ->
  R.isnan32 (X.l_min_ps a b) = false.
Proof.
  intros a b Ha Hb Nb. destruct (R.isnan32 a) eqn:Na.
  - unfold X.l_min_ps, X.of32. pose proof (nan_cmp_none_l a (fp32_of_bits b) Ha Na) as C.
    unfold fp32_compare in C. unfold R.of32 in C. rewrite C. exact Nb.
  - unfold X.l_min_ps, X.of32.
    destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[| |]|]; try exact Nb.
    exact Na.
Qed.

Lemma max_inr : forall a b, inr32 a -> inr32 b -> inr32 (X.l_max_ps a b).
Proof. intros a b Ha Hb. unfold X.l_max_ps, X.of32. destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[| |]|]; assumption. Qed.
Lemma min_inr : forall a b, inr32 a -> inr32 b -> inr32 (X.l_min_ps a b).
Proof. intros a b Ha Hb. unfold X.l_min_ps, X.of32. destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[| |]|]; assumption. Qed.

Lemma zq_trans : forall a b c, zq a b -> zq b c -> zq a c.
Proof.
  intros a b c [E1 | [Z1 Z2]] [E2 | [Z3 Z4]]; unfold zq.
  - left. congruence.
  - right. subst. split; assumption.
  - right. subst. split; assumption.
  - right. split; assumption.
Qed.

Lemma rfmax_ok : forall a b, inr32 a -> inr32 b -> R.isnan32 a = false -> R.isnan32 b = false ->
  inr32 (R.rv_fmax a b) /\ R.isnan32 (R.rv_fmax a b) = false.
Proof.
  intros a b Ha Hb Na Nb. unfold R.rv_fmax. rewrite Na, Nb.
  destruct (Binary.Bcompare 24 128 (R.of32 a) (R.of32 b)) as [[| |]|];
    first [(split; assumption) | (destruct (R.sign32 a); split; assumption)].
Qed.

Lemma rfmin_ok : forall a b, inr32 a -> inr32 b -> R.isnan32 a = false -> R.isnan32 b = false ->
  inr32 (R.rv_fmin a b) /\ R.isnan32 (R.rv_fmin a b) = false.
Proof.
  intros a b Ha Hb Na Nb. unfold R.rv_fmin. rewrite Na, Nb.
  destruct (Binary.Bcompare 24 128 (R.of32 a) (R.of32 b)) as [[| |]|];
    first [(split; assumption) | (destruct (R.sign32 a); split; assumption)].
Qed.

(* the two-step clamp  min(max(x, lo), hi): x86 with x, RVV with x', where x and x' are the same pattern or both NaN;
   the results are the same number (zero signs may differ) and neither is a NaN *)
Lemma clamp_rel : forall x x' lo hi, inr32 x -> inr32 x' -> inr32 lo -> inr32 hi ->
  R.isnan32 lo = false -> R.isnan32 hi = false -> N.nan_eqv x x' ->
  zq (X.l_min_ps (X.l_max_ps x lo) hi) (R.rv_fmin (R.rv_fmax x' lo) hi)
  /\ R.isnan32 (X.l_min_ps (X.l_max_ps x lo) hi) = false
  /\ R.isnan32 (R.rv_fmin (R.rv_fmax x' lo) hi) = false
  /\ inr32 (X.l_min_ps (X.l_max_ps x lo) hi) /\ inr32 (R.rv_fmin (R.rv_fmax x' lo) hi).
Proof.
  intros x x' lo hi Hx Hx' Hlo Hhi Nlo Nhi Heq.
  assert (Hm : zq (X.l_max_ps x lo) (R.rv_fmax x' lo)).
  { destruct Heq as [E | [Nx Nx']].
    - subst x'. apply max_XR; assumption.
    - destruct (max_nan_in x lo Hx Hlo Nlo Nx) as [E1 _]. destruct (max_nan_in x' lo Hx' Hlo Nlo Nx') as [_ E2].
      rewrite E1, E2. apply zq_refl. }
  assert (Hmx : inr32 (X.l_max_ps x lo)) by (apply max_inr; assumption).
  assert (Hmn : R.isnan32 (X.l_max_ps x lo) = false) by (apply max_not_nan; assumption).
  assert (Hr : inr32 (R.rv_fmax x' lo) /\ R.isnan32 (R.rv_fmax x' lo) = false).
  { destruct (R.isnan32 x') eqn:Nx'.
    - destruct (max_nan_in x' lo Hx' Hlo Nlo Nx') as [_ E2]. rewrite E2. split; assumption.
    - apply rfmax_ok; assumption. }
  destruct Hr as [Hr1 Hr2].
  assert (Hrmin : inr32 (R.rv_fmin (R.rv_fmax x' lo) hi) /\ R.isnan32 (R.rv_fmin (R.rv_fmax x' lo) hi) = false)
    by (apply rfmin_ok; assumption).
  assert (Hmin2 : inr32 (X.l_min_ps (X.l_max_ps x lo) hi)) by (apply min_inr; assumption).
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - eapply zq_trans.
    + apply (xmin_cong (X.l_max_ps x lo) (R.rv_fmax x' lo) hi); assumption.
    + apply (min_XR (R.rv_fmax x' lo) hi); assumption.
  - apply min_not_nan; assumption.
  - apply Hrmin.
  - exact Hmin2.
  - apply Hrmin.
Qed.
