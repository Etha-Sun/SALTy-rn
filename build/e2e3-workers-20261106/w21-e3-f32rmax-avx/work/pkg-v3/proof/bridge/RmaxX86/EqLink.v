(* Link between the value-order (vkey) maximum of the x86 side and QCP's numeric fp32_eq:
   two NON-NaN binary32 patterns with equal vkey are numerically equal (same pattern, or +0 / -0). *)
From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary Core.Raux.
From RmaxF32 Require Import LaneBase Core NanLink.
From X86Lanes Require Import AvxLists.
From RmaxX86 Require Import MaxV.
Local Open Scope Z_scope.

Lemma fp32_eq_refl_nn : forall x : fp32, isnanb (bits32 x) = false -> fp32_eq x x.
Proof.
  intros x H. unfold fp32_eq, fp32_compare.
  assert (HN : Binary.is_nan 24 128 x = false).
  { destruct (Binary.is_nan 24 128 x) eqn:E; [|reflexivity].
    exfalso. assert (isnanb (bits32 x) = true) by (apply isnanb_fp32_isNaN; unfold fp32_isNaN; exact E). congruence. }
  destruct x as [s|s|s pl Hpl|s m e Hf]; simpl in HN |- *; try discriminate.
  - destruct s; reflexivity.
  - destruct s; reflexivity.
  - rewrite (Bcompare_correct 24 128 (B754_finite 24 128 s m e Hf) (B754_finite 24 128 s m e Hf) eq_refl eq_refl).
    rewrite Rcompare_Eq; reflexivity.
Qed.

Lemma fp32_eq_zeros : forall a b, (a = 0 \/ a = 2147483648) -> (b = 0 \/ b = 2147483648) -> fp32_eq (of32 a) (of32 b).
Proof.
  intros a b Ha Hb. unfold fp32_eq, fp32_compare, of32, fp32_of_bits.
  destruct Ha as [-> | ->]; destruct Hb as [-> | ->]; vm_compute; reflexivity.
Qed.

Lemma fp32_eq_of_vkey : forall a b, inrange a -> inrange b -> isnanb a = false -> isnanb b = false ->
  vkey a = vkey b -> fp32_eq (of32 a) (of32 b).
Proof.
  intros a b Ha Hb Na Nb H.
  destruct (vkey_eq_num a b Ha Hb H) as [E | [Za Zb]].
  - subst b. apply fp32_eq_refl_nn. rewrite bits32_of32 by (unfold M32; unfold inrange, M32 in Ha; lia). exact Na.
  - apply fp32_eq_zeros.
    + unfold x86_iszero in Za. rewrite Z.eqb_eq in Za. unfold inrange, M32 in Ha. Z.to_euclidean_division_equations. lia.
    + unfold x86_iszero in Zb. rewrite Z.eqb_eq in Zb. unfold inrange, M32 in Hb. Z.to_euclidean_division_equations. lia.
Qed.
