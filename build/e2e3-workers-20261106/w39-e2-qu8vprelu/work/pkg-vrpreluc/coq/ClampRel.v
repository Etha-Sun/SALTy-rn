(* x86 MAXPS/MINPS (second operand unless the comparison strictly holds) versus RVV vfmax/vfmin
   (IEEE maximumNumber / minimumNumber), at the level of the unified library lane functions
   X86Base.l_max_ps / l_min_ps and RvvModel.rv_fmax / rv_fmin.  Only the sign of a zero can differ. *)
From Coq Require Import ZArith List Lia Bool Reals.
From Flocq.Core Require Import Core Raux.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From PreluSpec Require Import FloatComm FloatLane.
Local Open Scope Z_scope.

(* equal as numbers: identical patterns, or two zeros (any signs) *)
Definition zq (a b : Z) : Prop := a = b \/ (a mod 2147483648 = 0 /\ b mod 2147483648 = 0).

Lemma zq_refl : forall a, zq a a. Proof. intros; left; reflexivity. Qed.
Lemma zq_sym : forall a b, zq a b -> zq b a. Proof. intros a b [H|[H1 H2]]; [left; congruence | right; tauto]. Qed.

Definition is_zero32 (x : fp32) : bool := match x with Binary.B754_zero _ _ _ => true | _ => false end.

Lemma cmp_eq_cases : forall a b : fp32,
  fp32_compare a b = Some Datatypes.Eq -> a = b \/ (is_zero32 a = true /\ is_zero32 b = true).
Proof.
  intros a b C.
  destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; destruct b as [sb|sb|sb pb Pb|sb mb eb Hb];
    try (unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare in C; cbn in C;
      first [discriminate | match type of C with Some (if ?s then _ else _) = _ => destruct s; discriminate end]).
  - right; split; reflexivity.
  - unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare in C; cbn in C.
    destruct sa, sb; simpl in C; try discriminate; left; reflexivity.
  - left.
    pose proof (Binary.Bcompare_correct 24 128 (Binary.B754_finite 24 128 sa ma ea Ha)
      (Binary.B754_finite 24 128 sb mb eb Hb) eq_refl eq_refl) as Hc.
    unfold fp32_compare in C. rewrite Hc in C.
    injection C as C. apply Rcompare_Eq_inv in C.
    apply B2R_inj; auto.
Qed.

Lemma cmp_nan_l : forall a b : fp32, Binary.is_nan 24 128 a = true -> fp32_compare a b = None.
Proof. intros a b Na. destruct a; try discriminate Na. destruct b; reflexivity. Qed.

Lemma cmp_nan_r : forall a b : fp32, Binary.is_nan 24 128 b = true -> fp32_compare a b = None.
Proof. intros a b Nb. destruct b; try discriminate Nb. destruct a; reflexivity. Qed.

Lemma zero_bits : forall s, R.bits32 (Binary.B754_zero 24 128 s) mod 2147483648 = 0.
Proof. intros [|]; vm_compute; reflexivity. Qed.

Lemma bits_cmp_eq : forall a b, inr32 a -> inr32 b ->
  fp32_compare (R.of32 a) (R.of32 b) = Some Datatypes.Eq -> zq a b.
Proof.
  intros a b Ha Hb C. apply cmp_eq_cases in C. unfold inr32 in Ha, Hb.
  destruct C as [E|[Za Zb]].
  - left. rewrite <- (N.bits32_of32 a Ha), <- (N.bits32_of32 b Hb). f_equal. exact E.
  - right. destruct (R.of32 a) as [sa|sa|sa pa Pa|sa ma ea Ha'] eqn:Ea; try discriminate Za.
    destruct (R.of32 b) as [sb|sb|sb pb Pb|sb mb eb Hb'] eqn:Eb; try discriminate Zb.
    rewrite <- (N.bits32_of32 a Ha), <- (N.bits32_of32 b Hb). rewrite Ea, Eb.
    split; apply zero_bits.
Qed.

Lemma zero_cases : forall a, inr32 a -> a mod 2147483648 = 0 -> a = 0 \/ a = 2147483648.
Proof.
  intros a [H1 H2] H.
  pose proof (proj2 (Z.div_exact a 2147483648 ltac:(lia)) H) as D.
  remember (a / 2147483648) as q. clear Heqq.
  assert (q = 0 \/ q = 1) as [E|E] by (assert (0 <= q < 2) by nia; destruct (Z.eq_dec q 0); [left; assumption | right; lia]).
  - left. subst. lia.
  - right. subst. lia.
Qed.

Lemma zq_zero_cmp_cong : forall a a' b, inr32 a -> inr32 a' -> inr32 b ->
  a mod 2147483648 = 0 -> a' mod 2147483648 = 0 ->
  fp32_compare (R.of32 a) (R.of32 b) = fp32_compare (R.of32 a') (R.of32 b).
Proof.
  intros a a' b Ha Ha' Hb Za Za'.
  assert (Ca : a = 0 \/ a = 2147483648) by (apply zero_cases; assumption).
  assert (Ca' : a' = 0 \/ a' = 2147483648) by (apply zero_cases; assumption).
  assert (Z0 : fp32_compare (R.of32 0) (R.of32 b) = fp32_compare (R.of32 2147483648) (R.of32 b)).
  { unfold fp32_compare. destruct (R.of32 b) as [sb|sb|sb pb Pb|sb mb eb Hb']; reflexivity. }
  destruct Ca as [-> | ->]; destruct Ca' as [-> | ->]; first [reflexivity | exact Z0 | exact (eq_sym Z0)].
Qed.

