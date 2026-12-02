From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From Qs8Model Require Import RoundBounds.
Local Open Scope Z_scope.
Lemma qs8_mul_real : forall x y k,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->-100<=k<128 ->
 (Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y)<=bpow radix2 k)%R ->
 Binary.B2R 24 128(fp32_mul x y)=round radix2 fexp32(round_mode mode_NE)(Binary.B2R 24 128 x*Binary.B2R 24 128 y) /\
 Binary.is_finite 24 128(fp32_mul x y)=true.
Proof.
 intros x y k Hx Hy Hk Hr.
 pose proof(Binary.Bmult_correct 24 128 eq_refl eq_refl fp32_binary_nan mode_NE x y) as H.
 change(SpecFloat.fexp 24 128)with fexp32 in H.
 rewrite Rlt_bool_true in H by (apply qs8_round_finite_bound with(k:=k);assumption).
 unfold fp32_mul. rewrite Hx,Hy in H. tauto.
Qed.
Lemma qs8_add_real : forall x y k,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->-100<=k<128 ->
 (Rabs(Binary.B2R 24 128 x+Binary.B2R 24 128 y)<=bpow radix2 k)%R ->
 Binary.B2R 24 128(fp32_add x y)=round radix2 fexp32(round_mode mode_NE)(Binary.B2R 24 128 x+Binary.B2R 24 128 y) /\
 Binary.is_finite 24 128(fp32_add x y)=true.
Proof.
 intros x y k Hx Hy Hk Hr.
 pose proof(Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan mode_NE x y) as H.
 change(SpecFloat.fexp 24 128)with fexp32 in H.
 rewrite Rlt_bool_true in H by (apply qs8_round_finite_bound with(k:=k);assumption).
 unfold fp32_add. rewrite Hx,Hy in H. tauto.
Qed.
Print Assumptions qs8_mul_real.
Print Assumptions qs8_add_real.
From VektoRvv Require Import RvvModel.
Lemma qs8_fma_real : forall x y z k,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->Binary.is_finite 24 128 z=true ->-100<=k<128 ->
 (Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 z)<=bpow radix2 k)%R ->
 let f:=Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z in
 Binary.B2R 24 128 f=round radix2 fexp32(round_mode mode_NE)(Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 z) /\
 Binary.is_finite 24 128 f=true.
Proof.
 intros x y z k Hx Hy Hz Hk Hr.
 pose proof(Binary.Bfma_correct 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z Hx Hy Hz) as H.
 change(SpecFloat.fexp 24 128)with fexp32 in H.
 cbv zeta in H. rewrite Rlt_bool_true in H by(apply qs8_round_finite_bound with(k:=k);assumption).
 cbv zeta. tauto.
Qed.
Print Assumptions qs8_fma_real.
