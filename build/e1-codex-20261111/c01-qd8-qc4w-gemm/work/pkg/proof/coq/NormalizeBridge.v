From Coq Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.Binary.
From SimpleC.SL Require Import FloatLib.
Require Import VektoRvv.RvvModel.
Local Open Scope R_scope.

Lemma align_dyadics : forall m1 e1 m2 e2 : Z,
 let e := Z.min e1 e2 in
 F2R (Float radix2 (m1 * 2^(e1-e) + m2 * 2^(e2-e)) e) =
 F2R (Float radix2 m1 e1) + F2R (Float radix2 m2 e2).
Proof.
 intros m1 e1 m2 e2. cbv zeta. unfold F2R. cbn [Fnum Fexp].
 rewrite plus_IZR,!mult_IZR.
 rewrite !(IZR_Zpower radix2) by (pose proof (Z.le_min_l e1 e2);pose proof (Z.le_min_r e1 e2);lia).
 rewrite Rmult_plus_distr_r, !Rmult_assoc, <- !bpow_plus.
 replace (e1-Z.min e1 e2+Z.min e1 e2)%Z with e1 by lia.
 replace (e2-Z.min e1 e2+Z.min e1 e2)%Z with e2 by lia.
 reflexivity.
Qed.

Lemma product_dyadics : forall m1 e1 m2 e2:Z,
 F2R (Float radix2 (m1*m2) (e1+e2)) =
 F2R (Float radix2 m1 e1) * F2R (Float radix2 m2 e2).
Proof. intros. unfold F2R. cbn [Fnum Fexp]. rewrite mult_IZR,bpow_plus. ring. Qed.

Lemma normalized_fma_value : forall (fx fy fa:fp32) (m e:Z) s,
 Binary.is_finite 24 128 fx = true -> Binary.is_finite 24 128 fy = true ->
 Binary.is_finite 24 128 fa = true ->
 F2R (Float radix2 m e) = Binary.B2R 24 128 fx * Binary.B2R 24 128 fy + Binary.B2R 24 128 fa ->
 fp32_eq (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE m e s)
  (Binary.Bfma 24 128 eq_refl eq_refl RvvModel.rv_nan3 BinarySingleNaN.mode_NE fx fy fa).
Proof.
 intros fx fy fa m e s Hx Hy Ha Hval.
 pose proof (Binary.binary_normalize_correct 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE m e s) as Hn.
 pose proof (Binary.Bfma_correct 24 128 eq_refl eq_refl RvvModel.rv_nan3 BinarySingleNaN.mode_NE fx fy fa Hx Hy Ha) as Hf.
 rewrite Hval in Hn. cbv zeta in Hf.
 match type of Hn with context[if ?b then _ else _] => destruct b eqn:Eb end.
 - destruct Hn as [Hn [Fn Sn]]. destruct Hf as [Hf [Ff Sf]].
   unfold fp32_eq,fp32_compare. rewrite Binary.Bcompare_correct by assumption.
   rewrite Hn,Hf. rewrite Rcompare_Eq by reflexivity. reflexivity.
 - rewrite <- Hf in Hn. apply Binary.B2FF_inj in Hn.
   rewrite Hn.
   unfold fp32_eq,fp32_compare.
   (* Both overflow results coincide; nearest-even overflow is infinity. *)
   unfold Binary.binary_overflow in Hf.
   cbn [BinarySingleNaN.binary_overflow Binary.SF2FF] in Hf.
   destruct (Binary.Bfma 24 128 eq_refl eq_refl RvvModel.rv_nan3 BinarySingleNaN.mode_NE fx fy fa)
     as [s0|s0|s0 pl Hp|s0 mm ee Hb] eqn:E;inversion Hf.
   destruct s0;destruct (Rlt_bool (Binary.B2R 24 128 fx * Binary.B2R 24 128 fy + Binary.B2R 24 128 fa) 0);reflexivity.
Qed.

Print Assumptions normalized_fma_value.
