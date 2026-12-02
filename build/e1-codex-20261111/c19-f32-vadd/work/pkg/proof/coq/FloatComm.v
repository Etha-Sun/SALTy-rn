From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import FloatLib.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
Lemma qs8_snf_mul_comm : forall (x y:BinarySingleNaN.binary_float 24 128),
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE x y=
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE y x.
Proof.
 intros x y. apply BinarySingleNaN.B2SF_inj.
 destruct x;destruct y;
 unfold BinarySingleNaN.Bmult;cbn beta iota zeta;
 rewrite ?BinarySingleNaN.B2SF_SF2B.
all: try reflexivity.
all: try solve [pose proof(xorb_comm s s0);congruence].
all: pose proof(xorb_comm s s0);pose proof(Pos.mul_comm m m0);pose proof(Z.add_comm e e1);congruence.
Qed.
Lemma qs8_fp32_mul_comm : forall x y,fp32_mul x y=fp32_mul y x.
Proof. intros. unfold fp32_mul,Binary.Bmult,fp32_binary_nan. rewrite qs8_snf_mul_comm. reflexivity. Qed.
Print Assumptions qs8_fp32_mul_comm.

Lemma qs8_fplus_naive_comm : forall sx mx ex sy my ey ez,
 Fplus_naive sx mx ex sy my ey ez=Fplus_naive sy my ey sx mx ex ez.
Proof. intros. unfold Fplus_naive. apply Z.add_comm. Qed.
Lemma qs8_snf_add_comm : forall (x y:BinarySingleNaN.binary_float 24 128),
 @BinarySingleNaN.Bplus 24 128 eq_refl eq_refl mode_NE x y=
 @BinarySingleNaN.Bplus 24 128 eq_refl eq_refl mode_NE y x.
Proof.
 intros x y. destruct x;destruct y;unfold BinarySingleNaN.Bplus;cbn beta iota zeta;
 try reflexivity;try (solve [destruct s;destruct s0;reflexivity]).
 pose proof(Z.min_comm e e1).
 pose proof(qs8_fplus_naive_comm s m e s0 m0 e1 (Z.min e e1)). congruence.
Qed.
Lemma qs8_fp32_add_comm : forall x y,fp32_add x y=fp32_add y x.
Proof. intros. unfold fp32_add,Binary.Bplus,fp32_binary_nan. rewrite qs8_snf_add_comm. reflexivity. Qed.
Print Assumptions qs8_fp32_add_comm.
