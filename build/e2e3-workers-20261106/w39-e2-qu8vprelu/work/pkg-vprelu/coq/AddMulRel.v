(* x86 _mm256_add_ps / _mm256_mul_ps (relations over both operand orders) versus RVV vfadd / vfmul at lane level. *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From X86Lib Require X86Range.
From PreluSpec Require Import FloatComm FloatLane ClampRel ClampRel2.
Local Open Scope Z_scope.

(* ---- NaN facts for quiet() (adapted from the library cross-check of W16, xcB lemmas) *)
Lemma lorge : forall x, 0 <= x -> x <= Z.lor x 4194304.
Proof.
  intros x Hx. pose proof (Z.sub_lor_l_same_l 4194304 x) as H.
  assert (H0 : 0 <= 4194304) by lia.
  pose proof (proj2 (Z.land_nonneg 4194304 (Z.lnot x)) (or_introl H0)). lia.
Qed.

Lemma isnan_quiet : forall z, inr32 z -> R.isnan32 z = true -> inr32 (X.quiet z) /\ R.isnan32 (X.quiet z) = true.
Proof.
  intros z Hz Nz. unfold inr32 in Hz. split.
  - unfold X.quiet. unfold inr32. apply X86Range.lor_range; lia.
  - rewrite <- isnan_same. rewrite <- isnan_same in Nz.
    unfold X.isnan32, X.quiet in *. apply Z.ltb_lt in Nz. apply Z.ltb_lt.
    rewrite Z.land_lor_distr_l.
    assert (E : Z.land 4194304 2147483647 = 4194304) by reflexivity. rewrite E.
    assert (HN : 0 <= Z.land z 2147483647) by (apply Z.land_nonneg; lia).
    pose proof (lorge _ HN). lia.
Qed.

(* a NaN pattern gives a NaN float, and conversely *)
Lemma bits_nan : forall x, R.isnan32 (R.bits32 x) = Binary.is_nan 24 128 x.
Proof.
  intros x. destruct (Binary.is_nan 24 128 x) eqn:E.
  - apply N.nan_bits_isnan32. exact E.
  - destruct (R.isnan32 (R.bits32 x)) eqn:E2; [|reflexivity].
    exfalso. pose proof (R.bits32_range x) as Hr. unfold R.bits32 in *.
    pose proof (N.isnan32_is_nan (R.bits32 x) (proj1 Hr) E2) as H.
    rewrite N.of32_bits32 in H. congruence.
Qed.

Lemma bits_inr : forall x, inr32 (R.bits32 x).
Proof. intros x. exact (R.bits32_range x). Qed.

(* ------------------------------------------------------------ multiplication *)
Lemma bmult_swap_nan_eqv : forall n1 n2 x y,
  N.nan_eqv (R.bits32 (Binary.Bmult 24 128 eq_refl eq_refl n1 mode_NE x y))
            (R.bits32 (Binary.Bmult 24 128 eq_refl eq_refl n2 mode_NE y x)).
Proof.
  intros n1 n2 x y. unfold Binary.Bmult.
  rewrite (@bsn_mult_comm 24 128 _ _ mode_NE (Binary.B2BSN 24 128 y) (Binary.B2BSN 24 128 x)).
  apply N.BSN2B_nan_eqv.
Qed.

Lemma bmult_sel_nan_eqv : forall n1 n2 x y,
  N.nan_eqv (R.bits32 (Binary.Bmult 24 128 eq_refl eq_refl n1 mode_NE x y))
            (R.bits32 (Binary.Bmult 24 128 eq_refl eq_refl n2 mode_NE x y)).
Proof. intros n1 n2 x y. unfold Binary.Bmult. apply N.BSN2B_nan_eqv. Qed.

Lemma bmult_nan_in : forall n x y, (Binary.is_nan 24 128 x = true \/ Binary.is_nan 24 128 y = true) ->
  R.isnan32 (R.bits32 (Binary.Bmult 24 128 eq_refl eq_refl n mode_NE x y)) = true.
Proof.
  intros n x y H. rewrite bits_nan. unfold Binary.Bmult.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy]; simpl in H |- *;
    destruct H as [H|H]; try discriminate H; reflexivity.
Qed.

Lemma x86_mul_lane : forall a b r, inr32 a -> inr32 b -> X.ok_mul_ps a b r ->
  inr32 r /\ N.nan_eqv r (R.rv_fmul a b).
Proof.
  intros a b r Ha Hb Hok.
  assert (Hrv : R.rv_fmul a b = R.bits32 (Binary.Bmult 24 128 eq_refl eq_refl R.rv_nan2 mode_NE (R.of32 a) (R.of32 b)))
    by reflexivity.
  assert (Hnan : forall c d, inr32 c -> inr32 d -> (R.isnan32 c = true \/ R.isnan32 d = true) ->
      R.isnan32 (R.rv_fmul c d) = true).
  { intros c d Hc Hd H. unfold R.rv_fmul. apply bmult_nan_in.
    destruct H as [H|H]; [left; rewrite <- (isnan_is_nan c Hc); exact H | right; rewrite <- (isnan_is_nan d Hd); exact H]. }
  assert (Hcase : forall c d, inr32 c -> inr32 d -> (r = X.l_mul_ps c d) ->
      (c = a /\ d = b) \/ (c = b /\ d = a) ->
      inr32 r /\ N.nan_eqv r (R.rv_fmul a b)).
  { intros c d Hc Hd Er Hcd. subst r. unfold X.l_mul_ps, X.nan2. rewrite !(isnan_same).
    destruct (R.isnan32 c) eqn:Nc.
    - destruct (isnan_quiet c Hc Nc) as [Q1 Q2]. split; [exact Q1|]. right. split; [exact Q2|].
      apply Hnan; [destruct Hcd as [[<- _]|[<- _]]; assumption | destruct Hcd as [[_ <-]|[_ <-]]; assumption | ].
      destruct Hcd as [[<- <-]|[<- <-]]; [left; exact Nc | right; exact Nc].
    - destruct (R.isnan32 d) eqn:Nd.
      + destruct (isnan_quiet d Hd Nd) as [Q1 Q2]. split; [exact Q1|]. right. split; [exact Q2|].
        apply Hnan; [destruct Hcd as [[<- _]|[<- _]]; assumption | destruct Hcd as [[_ <-]|[_ <-]]; assumption | ].
        destruct Hcd as [[<- <-]|[<- <-]]; [right; exact Nd | left; exact Nd].
      + unfold X.core_mul. split; [apply bits_inr|].
        destruct Hcd as [[<- <-]|[<- <-]].
        * unfold R.rv_fmul. apply bmult_sel_nan_eqv.
        * unfold R.rv_fmul. apply bmult_swap_nan_eqv. }
  destruct Hok as [E | E].
  - apply (Hcase a b Ha Hb E). left. split; reflexivity.
  - apply (Hcase b a Hb Ha E). right. split; reflexivity.
Qed.
