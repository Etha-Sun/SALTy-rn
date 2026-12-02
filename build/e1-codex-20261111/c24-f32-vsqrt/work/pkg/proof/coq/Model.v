From Coq Require Import ZArith List Lia String Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope list_scope.
Definition UndefStructPredfloat32x4_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "float32x4_t" ->ₛ "s") 4.
Definition UndefStructPredfloat32x2_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "float32x2_t" ->ₛ "s") 2.
Definition sqrt_values (n:Z) (X:list fp32) : list fp32 :=
 vgen n (fun j => of32 (rv_fsqrt (bits32 (Znth j X (of32 0))))).
(* C-017b: active inputs have no NaN and square root generates no NaN.
   The sign/zero clause excludes negative nonzero inputs and retains -0. *)
Definition sqrt_ok (n:Z) (X:list fp32) : Prop :=
 Zlength X=n+3 /\ forall j, 0<=j<n ->
 isnan(bits32(Znth j X (of32 0)))=false /\
 (fsgn(bits32(Znth j X (of32 0))) && negb(iszero(bits32(Znth j X (of32 0)))) )%bool=false /\
 Binary.is_nan 24 128
   (Binary.Bsqrt 24 128 eq_refl eq_refl fp32_unary_nan BinarySingleNaN.mode_NE
     (Znth j X (of32 0)))=false.
Lemma sqrt_values_zero : forall X, sqrt_values 0 X=[].
Proof. reflexivity. Qed.
Lemma sqrt_values_length : forall n X, 0<=n -> Zlength(sqrt_values n X)=n.
Proof. intros. unfold sqrt_values. apply Zlength_vgen;lia. Qed.
Lemma sqrt_values_append : forall k n X,
 0<=k -> 0<=n -> k+n<=Zlength X ->
 sqrt_values k X ++ sqrt_values n (sublist k (Zlength X) X)=sqrt_values(k+n)X.
Proof.
 intros k n X Hk Hn HX. apply(proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_app,!sqrt_values_length by lia;reflexivity.
 - intros j Hj. rewrite Zlength_app,!sqrt_values_length in Hj by lia.
   destruct(Z_lt_dec j k).
   + rewrite app_Znth1 by(rewrite sqrt_values_length by lia;lia).
     unfold sqrt_values;rewrite !Znth_vgen by lia;reflexivity.
   + rewrite app_Znth2 by(rewrite sqrt_values_length by lia;lia).
     rewrite sqrt_values_length by lia. unfold sqrt_values.
     rewrite !Znth_vgen by lia. rewrite Znth_sublist by lia.
     replace(j-k+k)with j by lia;reflexivity.
Qed.
Lemma sqrt_lane_bridge : forall x,
 isnan(bits32 x)=false ->
 (fsgn(bits32 x) && negb(iszero(bits32 x)))%bool=false ->
 Binary.is_nan 24 128 (Binary.Bsqrt 24 128 eq_refl eq_refl fp32_unary_nan BinarySingleNaN.mode_NE x)=false ->
 nl_fsqrt(bits32 x)=rv_fsqrt(bits32 x).
Proof.
 intros x Hn Hs Hr. unfold nl_fsqrt. rewrite Hn,Hs.
 unfold rv_fsqrt. rewrite !NeonLib.of32_bits32.
 unfold Binary.Bsqrt in *.
 destruct(@BinarySingleNaN.Bsqrt 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE (Binary.B2BSN 24 128 x));
 try reflexivity.
 cbn in Hr. destruct(fp32_unary_nan x)as[z Hz];cbn in *;congruence.
Qed.
