From Coq Require Import ZArith Lia Bool.
From Flocq.IEEE754 Require Import Binary Bits.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma c12_abs_fields : forall b,
 b mod 2147483648=b mod 8388608+8388608*((b/8388608) mod 256).
Proof.
 intro b.
 pose proof (Z.div_mod b 8388608 ltac:(lia)) as H1.
 pose proof (Z.div_mod (b/8388608) 256 ltac:(lia)) as H2.
 pose proof (Z.mod_pos_bound b 8388608 ltac:(lia)) as M.
 pose proof (Z.mod_pos_bound (b/8388608) 256 ltac:(lia)) as E.
 replace b with ((b mod 8388608+8388608*((b/8388608) mod 256))+
  (b/8388608/256)*2147483648) at 1 by nia.
 rewrite Z.mod_add by lia. apply Z.mod_small;nia.
Qed.
Lemma c12_nan_bits_link : forall b,NeonLib.isnan b=RvvModel.isnan32 b.
Proof.
 intro b;unfold NeonLib.isnan,NeonLib.fexp,NeonLib.fman,RvvModel.isnan32.
 pose proof (c12_abs_fields b) as E.
 pose proof (Z.mod_pos_bound b 8388608 ltac:(lia)) as M.
 pose proof (Z.mod_pos_bound (b/8388608) 256 ltac:(lia)) as X.
 destruct (((b/8388608) mod 256)=?255) eqn:HE;
 destruct (b mod 8388608=?0) eqn:HM;
 destruct (2139095040 <? b mod 2147483648) eqn:HB;try reflexivity.
 all: (apply Z.eqb_eq in HE || apply Z.eqb_neq in HE).
 all: (apply Z.eqb_eq in HM || apply Z.eqb_neq in HM).
 all: (apply Z.ltb_lt in HB || apply Z.ltb_ge in HB);nia.
Qed.
Lemma c12_abs_bits_nan : forall b,NeonLib.isnan (Z.land b 2147483647)=NeonLib.isnan b.
Proof.
 intro b;rewrite !c12_nan_bits_link;unfold RvvModel.isnan32.
 change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia.
 change (2^31) with 2147483648. rewrite Z.mod_mod by lia;reflexivity.
Qed.
Lemma c12_bits_of32_identity : forall b,0<=b<4294967296 ->NeonLib.bits32 (NeonLib.of32 b)=b.
Proof.
 intros b H;unfold NeonLib.bits32,NeonLib.of32,bits_of_fp32,fp32_of_bits,Bits.bits_of_b32,Bits.b32_of_bits.
 apply Bits.bits_of_binary_float_of_bits;exact H.
Qed.
Lemma c12_of32_nonnan : forall b,0<=b<4294967296 ->NeonLib.isnan b=false ->
 Binary.is_nan 24 128 (NeonLib.of32 b)=false.
Proof.
 intros b Hb HN. destruct (Binary.is_nan 24 128 (NeonLib.of32 b)) eqn:E;[|reflexivity].
 apply bits_nan in E;rewrite c12_bits_of32_identity in E by exact Hb;congruence.
Qed.
Print Assumptions c12_nan_bits_link.
Print Assumptions c12_abs_bits_nan.
Print Assumptions c12_of32_nonnan.
