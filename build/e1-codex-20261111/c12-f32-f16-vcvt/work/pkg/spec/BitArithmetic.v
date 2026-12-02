From Coq Require Import ZArith Lia Lra Reals Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C12 Require Import Literals Numeric BitFacts NanBridge NumericBridge.
Local Open Scope Z_scope.
Lemma c12_overflow_nonnan : forall (r:fp32) s,
 Binary.B2FF 24 128 r=Binary.binary_overflow 24 128 mode_NE s ->Binary.is_nan 24 128 r=false.
Proof.
 intros r s H. change (Binary.B2FF 24 128 r=F754_infinity s) in H.
 destruct r;cbn;try reflexivity;discriminate H.
Qed.
Lemma c12_finite_mult_nonnan : forall nan (x y:fp32),
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->
 Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE x y)=false.
Proof.
 intros nan x y Fx Fy.
 pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl nan mode_NE x y) as H.
 destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE)
  (Binary.B2R 24 128 x*Binary.B2R 24 128 y))) (bpow radix2 128)).
 - destruct H as [_ [F _]];rewrite Fx,Fy in F;apply c12_finite_nonnan;exact F.
 - eapply c12_overflow_nonnan;exact H.
Qed.
Lemma c12_finite_add_nonnan : forall (x y:fp32),
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->
 Binary.is_nan 24 128 (fp32_add x y)=false.
Proof.
 intros x y Fx Fy.
 pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan mode_NE x y Fx Fy) as H.
 destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE)
  (Binary.B2R 24 128 x+Binary.B2R 24 128 y))) (bpow radix2 128)).
 - destruct H as [_ [F _]];apply c12_finite_nonnan;exact F.
 - destruct H as [H _];eapply c12_overflow_nonnan;exact H.
Qed.
Lemma c12_high_nonnan : forall (x:fp32),
 Binary.is_nan 24 128 x=false ->Binary.Bsign 24 128 x=false ->
 Binary.is_nan 24 128 (fp32_mul x f16_scale_hi)=false.
Proof.
 intros x Nx Sx;destruct (c12_positive_finite_or_inf x Nx Sx) as [Fx|Ex].
 - unfold fp32_mul;apply c12_finite_mult_nonnan;[exact Fx|reflexivity].
 - rewrite Ex,c12_scale_inf_hi;reflexivity.
Qed.
Lemma c12_low_nonnan : forall (y:fp32),Binary.is_nan 24 128 y=false ->
 Binary.is_nan 24 128 (fp32_mul y f16_scale_lo)=false.
Proof.
 intros [s|s|s pl H|s m e H] N;cbn in N;try discriminate;
 try (unfold fp32_mul;apply c12_finite_mult_nonnan;reflexivity).
 rewrite c12_lo_constructor;reflexivity.
Qed.
Lemma c12_scaled_finite_or_inf : forall (x:fp32),
 Binary.is_nan 24 128 x=false ->Binary.Bsign 24 128 x=false ->
 let p:=fp32_mul (fp32_mul x f16_scale_hi) f16_scale_lo in
 Binary.is_finite 24 128 p=true \/p=Binary.B754_infinity 24 128 false.
Proof.
 intros x Nx Sx;cbv zeta.
 destruct (c12_positive_finite_or_inf x Nx Sx) as [Fx|Ex].
 - destruct (c12_high_scale_cases x Fx Sx) as [[Fy [Ry Bound]]|E].
   + left;apply (proj2 (c12_low_multiply_exact32 fp32_binary_nan x
      (fp32_mul x f16_scale_hi) Fx Fy Ry Bound)).
   + right;rewrite E,c12_scale_inf_lo;reflexivity.
 - right;rewrite Ex,c12_scale_inf_hi,c12_scale_inf_lo;reflexivity.
Qed.
Lemma c12_scaled_add_nonnan : forall (x b:fp32),
 Binary.is_nan 24 128 x=false ->Binary.Bsign 24 128 x=false ->
 Binary.is_nan 24 128 b=false ->Binary.Bsign 24 128 b=false ->
 Binary.is_nan 24 128 (fp32_add (fp32_mul (fp32_mul x f16_scale_hi) f16_scale_lo) b)=false.
Proof.
 intros x b Nx Sx Nb Sb.
 destruct (c12_scaled_finite_or_inf x Nx Sx) as [Fp|Ep].
 - destruct (c12_positive_finite_or_inf b Nb Sb) as [Fb|Eb].
   + apply c12_finite_add_nonnan;assumption.
   + rewrite Eb,c12_finite_add_inf by exact Fp;reflexivity.
 - rewrite Ep,c12_positive_inf_add by assumption;reflexivity.
Qed.
Lemma c12_bits_nonnan : forall (x:fp32),Binary.is_nan 24 128 x=false ->NeonLib.isnan (NeonLib.bits32 x)=false.
Proof.
 intros x N;destruct (NeonLib.isnan (NeonLib.bits32 x)) eqn:E;[|reflexivity].
 apply isnan_is_nan_iff in E;congruence.
Qed.
Print Assumptions c12_scaled_add_nonnan.
Print Assumptions c12_bits_nonnan.
Lemma c12_nl_mul_bits : forall (x y:fp32),
 Binary.is_nan 24 128 x=false ->Binary.is_nan 24 128 y=false ->
 Binary.is_nan 24 128 (fp32_mul x y)=false ->
 nl_fmul (NeonLib.bits32 x) (NeonLib.bits32 y)=NeonLib.bits32 (fp32_mul x y).
Proof.
 intros x y Nx Ny Nr.
 transitivity (NeonLib.bits32 (fp32_mul (NeonLib.of32 (NeonLib.bits32 x)) (NeonLib.of32 (NeonLib.bits32 y)))).
 - apply nl_fmul_nonnan;try (apply c12_bits_nonnan;assumption).
   rewrite !of32_bits32;apply c12_bits_nonnan;exact Nr.
 - rewrite !of32_bits32;reflexivity.
Qed.
Lemma c12_nl_add_bits : forall (x y:fp32),
 Binary.is_nan 24 128 x=false ->Binary.is_nan 24 128 y=false ->
 Binary.is_nan 24 128 (fp32_add x y)=false ->
 nl_fadd (NeonLib.bits32 x) (NeonLib.bits32 y)=NeonLib.bits32 (fp32_add x y).
Proof.
 intros x y Nx Ny Nr.
 transitivity (NeonLib.bits32 (fp32_add (NeonLib.of32 (NeonLib.bits32 x)) (NeonLib.of32 (NeonLib.bits32 y)))).
 - apply nl_fadd_nonnan;try (apply c12_bits_nonnan;assumption).
   rewrite !of32_bits32;apply c12_bits_nonnan;exact Nr.
 - rewrite !of32_bits32;reflexivity.
Qed.
Definition c12_bias_bits (b:Z):Z :=Z.max
 (Z.land (NeonLib.w32 (NeonLib.nl_fabs b+125829120)) 2139095040) 1073741824.
Definition c12_arm_core_bits (b:Z):Z :=nl_fadd
 (nl_fmul (nl_fmul (NeonLib.nl_fabs b) 2004877312) 142606336) (c12_bias_bits b).
Definition c12_rvv_core_bits (b:Z):Z :=rv_ffma
 (rv_fmul (NeonLib.nl_fabs b) 2004877312) 142606336 (c12_bias_bits b).
Theorem c12_core_bits_equivalence : forall b,0<=b<4294967296 ->NeonLib.isnan b=false ->
 c12_arm_core_bits b=c12_rvv_core_bits b.
Proof.
 intros b Hb N.
 set (a:=NeonLib.nl_fabs b). set (bb:=c12_bias_bits b).
 assert (Ha:0<=a<2147483648).
 { unfold a,NeonLib.nl_fabs;change 2147483647 with (Z.ones 31);rewrite Z.land_ones by lia.
   change (2^31) with 2147483648;apply Z.mod_pos_bound;lia. }
 assert (Na:NeonLib.isnan a=false) by (unfold a,NeonLib.nl_fabs;rewrite c12_abs_bits_nan;exact N).
 assert (HB:1073741824<=bb<2147483648 /\bb mod 8388608=0).
 { unfold bb,c12_bias_bits;apply c12_bias_bits_bounds. }
 assert (NB:NeonLib.isnan bb=false) by (unfold bb,c12_bias_bits;apply c12_bias_nonnan).
 set (x:=NeonLib.of32 a). set (bias:=NeonLib.of32 bb).
 assert (Nx:Binary.is_nan 24 128 x=false) by (apply c12_of32_nonnan;[lia|exact Na]).
 assert (Sx:Binary.Bsign 24 128 x=false) by (apply c12_of32_sign_positive;exact Ha).
 assert (Nb:Binary.is_nan 24 128 bias=false) by (apply c12_of32_nonnan;[lia|exact NB]).
 assert (Sb:Binary.Bsign 24 128 bias=false) by (apply c12_of32_sign_positive;lia).
 assert (PB:Binary.is_finite 24 128 bias=true ->(2<=Binary.B2R 24 128 bias)%R).
 { intros F;apply c12_bias_real_positive;[lia|tauto|exact F]. }
 assert (EX:NeonLib.bits32 x=a) by (apply c12_bits_of32_identity;lia).
 assert (EB:NeonLib.bits32 bias=bb) by (apply c12_bits_of32_identity;lia).
 assert (NH:Binary.is_nan 24 128 f16_scale_hi=false) by reflexivity.
 assert (NL:Binary.is_nan 24 128 f16_scale_lo=false) by reflexivity.
 pose proof (c12_high_nonnan x Nx Sx) as NY.
 pose proof (c12_low_nonnan (fp32_mul x f16_scale_hi) NY) as NP.
 pose proof (c12_scaled_add_nonnan x bias Nx Sx Nb Sb) as NC.
 pose proof (c12_nl_mul_bits x f16_scale_hi Nx NH NY) as AH.
 rewrite EX in AH. change (NeonLib.bits32 f16_scale_hi) with 2004877312 in AH.
 pose proof (c12_nl_mul_bits (fp32_mul x f16_scale_hi) f16_scale_lo NY NL NP) as AL.
 change (NeonLib.bits32 f16_scale_lo) with 142606336 in AL.
 pose proof (c12_nl_add_bits (fp32_mul (fp32_mul x f16_scale_hi) f16_scale_lo) bias NP Nb NC) as AA.
 rewrite EB in AA.
 assert (RH:rv_fmul a 2004877312=NeonLib.bits32 (fp32_mul x f16_scale_hi)).
 { unfold rv_fmul;change (NeonLib.bits32 (Binary.Bmult 24 128 eq_refl eq_refl rv_nan2 mode_NE x f16_scale_hi)=
   NeonLib.bits32 (fp32_mul x f16_scale_hi)).
   f_equal;symmetry;apply c12_mult_nonnan_irrelevant;exact NY. }
 change (nl_fadd (nl_fmul (nl_fmul a 2004877312) 142606336) bb=rv_ffma (rv_fmul a 2004877312) 142606336 bb).
 rewrite AH,AL,AA,RH.
 unfold rv_ffma. change (NeonLib.bits32 (fp32_add (fp32_mul (fp32_mul x f16_scale_hi) f16_scale_lo) bias)=
  NeonLib.bits32 (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE
   (NeonLib.of32 (NeonLib.bits32 (fp32_mul x f16_scale_hi))) f16_scale_lo bias)).
 rewrite of32_bits32;f_equal;symmetry;apply c12_core_arithmetic_equivalence;assumption.
Qed.
Print Assumptions c12_core_bits_equivalence.
