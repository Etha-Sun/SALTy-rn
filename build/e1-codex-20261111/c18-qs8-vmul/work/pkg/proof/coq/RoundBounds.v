From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.
Lemma qs8_round_error_power : forall x k, -100<=k ->
 (Rabs x<=bpow radix2 k)%R ->
 (Rabs(round radix2 fexp32(round_mode mode_NE)x-x)<=bpow radix2(k-24))%R.
Proof.
 intros x k Hk Hx.
 assert(M:Monotone_exp fexp32) by(unfold fexp32;apply FLT_exp_monotone).
 assert(V:Valid_exp fexp32) by(unfold fexp32;apply FLT_exp_valid;reflexivity).
 pose proof(error_le_half_ulp radix2 fexp32 (fun z=>negb(Z.even z)) x) as H.
 change(round radix2 fexp32(round_mode mode_NE)x)with(round radix2 fexp32(Znearest(fun z=>negb(Z.even z)))x).
 assert(U:(ulp radix2 fexp32 x<=bpow radix2(k-23))%R).
 { replace(bpow radix2(k-23)) with(ulp radix2 fexp32(bpow radix2 k)).
   - apply ulp_le;try assumption. rewrite (Rabs_pos_eq (bpow radix2 k)(bpow_ge_0 radix2 k)). exact Hx.
   - rewrite ulp_bpow. f_equal. unfold fexp32,FLT_exp;cbn. lia. }
 assert(E:(/2*bpow radix2(k-23)=bpow radix2(k-24))%R).
 { replace(k-23) with(k-24+1) by lia. rewrite bpow_plus,bpow_1. cbn. field. }
 rewrite <-E. eapply Rle_trans;[exact H|]. nra.
Qed.
Print Assumptions qs8_round_error_power.
Lemma qs8_round_bounded : forall x k,-100<=k ->
 (Rabs x<=bpow radix2 k)%R ->
 (Rabs(round radix2 fexp32(round_mode mode_NE)x)<=bpow radix2 k)%R.
Proof.
 intros x k Hk Hx. apply abs_round_le_generic;try assumption.
 - unfold fexp32. apply FLT_exp_valid;reflexivity.
 - apply valid_rnd_round_mode.
 - apply generic_format_bpow. unfold fexp32,FLT_exp;cbn. lia.
Qed.
Lemma qs8_round_finite_bound : forall x k,-100<=k<128 ->
 (Rabs x<=bpow radix2 k)%R ->
 (Rabs(round radix2 fexp32(round_mode mode_NE)x)<bpow radix2 128)%R.
Proof.
 intros x k Hk Hx. pose proof(qs8_round_bounded x k ltac:(lia) Hx).
 assert((bpow radix2 k<bpow radix2 128)%R) by(apply bpow_lt;lia). lra.
Qed.
Print Assumptions qs8_round_bounded.
