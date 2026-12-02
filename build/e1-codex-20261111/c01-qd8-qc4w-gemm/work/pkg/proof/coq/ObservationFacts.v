From Coq Require Import ZArith Bool Reals Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import Core.Core IEEE754.Binary IEEE754.BinarySingleNaN.

Definition fp_observed (a b:fp32) := fp32_eq a b \/
 (Binary.is_nan 24 128 a=true /\ Binary.is_nan 24 128 b=true).

Lemma numeric_eq_cases : forall a b,
 fp32_eq a b ->
 (Binary.is_finite 24 128 a=true /\ Binary.is_finite 24 128 b=true /\
  Binary.B2R 24 128 a=Binary.B2R 24 128 b) \/
 exists s, a=Binary.B754_infinity 24 128 s /\ b=Binary.B754_infinity 24 128 s.
Proof.
 intros a b H.
 destruct (Binary.is_finite 24 128 a) eqn:Fa;destruct (Binary.is_finite 24 128 b) eqn:Fb.
 { left;split;[reflexivity|];split;[reflexivity|].
   unfold fp32_eq,fp32_compare in H.
   rewrite Binary.Bcompare_correct in H by assumption.
   inversion H. apply Rcompare_Eq_inv;assumption. }
 all: destruct a as [sa|sa|sa pa Hpa|sa ma ea Hma];
      destruct b as [sb|sb|sb pb Hpb|sb mb eb Hmb];
      cbn [Binary.is_finite] in Fa,Fb;try discriminate;
      unfold fp32_eq,fp32_compare,Binary.Bcompare,BinarySingleNaN.Bcompare in H;
      cbn [Binary.B2BSN BinarySingleNaN.B2SF SpecFloat.SFcompare] in H;
      destruct sa,sb;try discriminate H;right;eauto.
Qed.
Lemma numeric_eq_finite : forall a b,
 Binary.is_finite 24 128 a=true -> Binary.is_finite 24 128 b=true ->
 Binary.B2R 24 128 a=Binary.B2R 24 128 b ->fp32_eq a b.
Proof.
 intros a b Ha Hb H. unfold fp32_eq,fp32_compare.
 rewrite Binary.Bcompare_correct by assumption. rewrite H.
 rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.
Lemma finite_not_nan : forall f:fp32,
 Binary.is_finite 24 128 f=true -> Binary.is_nan 24 128 f=false.
Proof. intros f H;destruct f;try discriminate H;reflexivity. Qed.
Lemma numeric_eq_not_nan : forall a b,
 fp32_eq a b -> Binary.is_nan 24 128 a=false /\ Binary.is_nan 24 128 b=false.
Proof.
 intros a b H. destruct (numeric_eq_cases a b H) as [[Ha [Hb Hv]]|[s [Ha Hb]]].
 - split;apply finite_not_nan;assumption.
 - subst;split;reflexivity.
Qed.
Lemma numeric_eq_symmetric : forall a b,fp32_eq a b ->fp32_eq b a.
Proof.
 intros a b H. destruct (numeric_eq_cases a b H) as [[Ha [Hb Hv]]|[s [Ha Hb]]].
 - apply numeric_eq_finite;congruence.
 - subst;destruct s;reflexivity.
Qed.
Lemma numeric_eq_transitive : forall a b c,
 fp32_eq a b ->fp32_eq b c ->fp32_eq a c.
Proof.
 intros a b c Hab Hbc.
 destruct (numeric_eq_cases a b Hab) as [[Ha [Hb Hv]]|[s [Ea Eb]]];
 destruct (numeric_eq_cases b c Hbc) as [[Hb' [Hc Hv']]|[t [Eb' Ec]]].
 - apply numeric_eq_finite;congruence.
 - subst b;discriminate Hb.
 - subst b;discriminate Hb'.
 - subst a b c. inversion Eb'. subst t. destruct s;reflexivity.
Qed.
Lemma fp_observed_transitive : forall a b c,
 fp_observed a b ->fp_observed b c ->fp_observed a c.
Proof.
 intros a b c [Hab|[Ha Hb]] [Hbc|[Hb' Hc]].
 - left;eapply numeric_eq_transitive;eassumption.
 - destruct (numeric_eq_not_nan a b Hab);congruence.
 - destruct (numeric_eq_not_nan b c Hbc);congruence.
 - right;auto.
Qed.
Print Assumptions fp_observed_transitive.
