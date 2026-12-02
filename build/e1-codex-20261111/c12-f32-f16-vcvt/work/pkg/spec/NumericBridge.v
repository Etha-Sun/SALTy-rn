(* Arithmetic case split for the two scaling instructions; no domain restriction. *)
From Coq Require Import ZArith Lia Lra Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C12 Require Import Literals Numeric BitFacts.
Local Open Scope R_scope.
Lemma c12_high_scale_cases : forall (x:fp32),
 Binary.is_finite 24 128 x=true ->Binary.Bsign 24 128 x=false ->
 let y:=fp32_mul x f16_scale_hi in
 (Binary.is_finite 24 128 y=true /\
  Binary.B2R 24 128 y=Binary.B2R 24 128 x*bpow radix2 112 /\
  Rabs (Binary.B2R 24 128 x*bpow radix2 112)<bpow radix2 128) \/
 y=Binary.B754_infinity 24 128 false.
Proof.
 intros x Fx Sx;cbv zeta.
 pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl fp32_binary_nan mode_NE x f16_scale_hi) as H.
 rewrite c12_hi_real in H.
 assert (E:round radix2 fexp32 (round_mode mode_NE) (Binary.B2R 24 128 x*bpow radix2 112)=
   Binary.B2R 24 128 x*bpow radix2 112).
 { apply round_generic;[apply valid_rnd_round_mode|].
   apply c12_format_shift_up;[lia|apply Binary.generic_format_B2R]. }
 change (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE) (Binary.B2R 24 128 x*bpow radix2 112)=
   Binary.B2R 24 128 x*bpow radix2 112) in E.
 rewrite E in H.
 destruct (Rlt_bool (Rabs (Binary.B2R 24 128 x*bpow radix2 112)) (bpow radix2 128)) eqn:B.
 - left. destruct H as [R [F S]]. split;[|split].
   + rewrite Fx in F. exact F.
   + exact R.
   + apply c12_Rlt_bool_true_inv in B;exact B.
 - right. unfold fp32_mul;apply Binary.B2FF_inj. rewrite H,Sx.
   change (Binary.Bsign 24 128 f16_scale_hi) with false.
   reflexivity.
Qed.
Lemma c12_BSN2B_nonnan_irrelevant : forall
 (n1 n2:{r:fp32 | Binary.is_nan 24 128 r=true}) (r:BinarySingleNaN.binary_float 24 128),
 Binary.is_nan 24 128 (Binary.BSN2B 24 128 n1 r)=false ->
 Binary.BSN2B 24 128 n1 r=Binary.BSN2B 24 128 n2 r.
Proof.
 intros n1 n2 [s|s| |s m e H];cbn [Binary.BSN2B];intros HN;try reflexivity.
 rewrite Binary.is_nan_build_nan in HN;discriminate.
Qed.
Lemma c12_mult_nonnan_irrelevant : forall
 (n1 n2:fp32->fp32->{r:fp32 | Binary.is_nan 24 128 r=true}) x y,
 Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl n1 mode_NE x y)=false ->
 Binary.Bmult 24 128 eq_refl eq_refl n1 mode_NE x y=
 Binary.Bmult 24 128 eq_refl eq_refl n2 mode_NE x y.
Proof. intros;unfold Binary.Bmult in *;apply c12_BSN2B_nonnan_irrelevant;assumption. Qed.
Print Assumptions c12_high_scale_cases.
Print Assumptions c12_mult_nonnan_irrelevant.
Lemma c12_finite_nonnan : forall (x:fp32),Binary.is_finite 24 128 x=true ->Binary.is_nan 24 128 x=false.
Proof. intros [s|s|s p H|s m e H];cbn;intros;congruence. Qed.
Lemma c12_positive_finite_or_inf : forall (x:fp32),
 Binary.is_nan 24 128 x=false ->Binary.Bsign 24 128 x=false ->
 Binary.is_finite 24 128 x=true \/ x=Binary.B754_infinity 24 128 false.
Proof. intros [s|s|s p H|s m e H];cbn;intros HN HS;try discriminate;try (left;reflexivity);right;now subst s. Qed.
Lemma c12_signfalse_nonnegative : forall (x:fp32),Binary.Bsign 24 128 x=false -> (0<=Binary.B2R 24 128 x)%R.
Proof.
 intros [s|s|s p H|s m e H];cbn;intros S;subst s;try lra.
 unfold F2R;cbn;apply Rmult_le_pos;[apply IZR_le;lia|apply bpow_ge_0].
Qed.
Lemma c12_lo_constructor : f16_scale_lo=@Binary.B754_finite 24 128 false 8388608 (-133) eq_refl.
Proof. apply Binary.B2FF_inj;vm_compute;reflexivity. Qed.
Lemma c12_positive_inf_add : forall (b:fp32),
 Binary.is_nan 24 128 b=false ->Binary.Bsign 24 128 b=false ->
 fp32_add (Binary.B754_infinity 24 128 false) b=Binary.B754_infinity 24 128 false.
Proof. intros [s|s|s p H|s m e H];cbn;intros N S;try discriminate;subst s;reflexivity. Qed.
Lemma c12_finite_add_inf : forall (p:fp32),Binary.is_finite 24 128 p=true ->
 fp32_add p (Binary.B754_infinity 24 128 false)=Binary.B754_infinity 24 128 false.
Proof. intros [s|s|s pl H|s m e H];cbn;intros;try discriminate;reflexivity. Qed.
Lemma c12_inf_scaled_fma : forall (b:fp32),
 Binary.is_nan 24 128 b=false ->Binary.Bsign 24 128 b=false ->
 Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE (Binary.B754_infinity 24 128 false) f16_scale_lo b=
 Binary.B754_infinity 24 128 false.
Proof.
 intros [s|s|s pl H|s m e H];cbn;intros N S;try discriminate;subst s;
 reflexivity.
Qed.
Lemma c12_finite_scaled_fma_inf : forall (y:fp32),Binary.is_finite 24 128 y=true ->
 Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE y f16_scale_lo (Binary.B754_infinity 24 128 false)=
 Binary.B754_infinity 24 128 false.
Proof.
 intros [s|s|s pl H|s m e H];cbn;intros F;try discriminate;reflexivity.
Qed.
Lemma c12_scale_inf_hi : fp32_mul (Binary.B754_infinity 24 128 false) f16_scale_hi=Binary.B754_infinity 24 128 false.
Proof. apply Binary.B2FF_inj;vm_compute;reflexivity. Qed.
Lemma c12_scale_inf_lo : fp32_mul (Binary.B754_infinity 24 128 false) f16_scale_lo=Binary.B754_infinity 24 128 false.
Proof. rewrite c12_lo_constructor;reflexivity. Qed.
Theorem c12_core_arithmetic_equivalence : forall (x b:fp32),
 Binary.is_nan 24 128 x=false ->Binary.Bsign 24 128 x=false ->
 Binary.is_nan 24 128 b=false ->Binary.Bsign 24 128 b=false ->
 (Binary.is_finite 24 128 b=true ->2<=Binary.B2R 24 128 b) ->
 Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE
   (fp32_mul x f16_scale_hi) f16_scale_lo b=
 fp32_add (fp32_mul (fp32_mul x f16_scale_hi) f16_scale_lo) b.
Proof.
 intros x b Nx Sx Nb Sb Bpos.
 destruct (c12_positive_finite_or_inf x Nx Sx) as [Fx|Ex].
 - destruct (c12_high_scale_cases x Fx Sx) as [[Fy [Ry Bound]]|Ey].
   + set (y:=fp32_mul x f16_scale_hi) in *.
     pose proof (c12_low_multiply_exact32 fp32_binary_nan x y Fx Fy Ry Bound) as [Rp Fp].
     assert (EP:Binary.B2R 24 128 (fp32_mul y f16_scale_lo)=Binary.B2R 24 128 y*Binary.B2R 24 128 f16_scale_lo).
     { unfold fp32_mul at 1. rewrite Rp,Ry,c12_lo_real,Rmult_assoc,<-bpow_plus;reflexivity. }
     destruct (c12_positive_finite_or_inf b Nb Sb) as [Fb|Eb].
     * apply c12_fma_exact_positive;try assumption.
       -- reflexivity.
       -- unfold fp32_mul at 1;rewrite Rp;apply Rmult_le_pos;[apply c12_signfalse_nonnegative;exact Sx|apply bpow_ge_0].
       -- apply Bpos;exact Fb.
     * rewrite Eb,c12_finite_scaled_fma_inf by exact Fy.
       rewrite c12_finite_add_inf by exact Fp;reflexivity.
   + rewrite Ey,c12_scale_inf_lo,c12_positive_inf_add by assumption.
     apply c12_inf_scaled_fma;assumption.
 - rewrite Ex,c12_scale_inf_hi,c12_scale_inf_lo,c12_positive_inf_add by assumption.
   apply c12_inf_scaled_fma;assumption.
Qed.
Print Assumptions c12_core_arithmetic_equivalence.
