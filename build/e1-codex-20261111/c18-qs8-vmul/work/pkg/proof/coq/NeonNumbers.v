From Coq Require Import ZArith List Lia Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From Qs8Model Require Import FpCompute.
Local Open Scope Z_scope.
Lemma qs8_normalize_finite : forall z,-2147483648<=z<=2147483647 ->
 Binary.is_finite 24 128 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE z 0 false)=true.
Proof.
 intros z Hz. pose proof (binary_normalize_correct 24 128 eq_refl eq_refl mode_NE z 0 false) as H.
 change (SpecFloat.fexp 24 128) with fexp32 in H.
 assert (HZ:F2R(Float radix2 z 0)=IZR z) by (unfold F2R;simpl;ring).
 rewrite HZ in H.
 assert (Hv:Valid_exp fexp32) by (unfold fexp32;apply FLT_exp_valid;reflexivity).
 assert (Hr:Valid_rnd(round_mode mode_NE)) by apply valid_rnd_round_mode.
 assert (Hb:(Rabs (round radix2 fexp32 (round_mode mode_NE)(IZR z))<=bpow radix2 31)%R).
 { apply abs_round_le_generic;try assumption.
   - apply generic_format_bpow. unfold fexp32,FLT_exp;simpl;lia.
   - assert (Hz1:(IZR z<=IZR 2147483648)%R) by (apply IZR_le;lia).
     assert (Hz2:(IZR (-2147483648)<=IZR z)%R) by (apply IZR_le;lia).
     replace(bpow radix2 31) with (IZR 2147483648) by (simpl;lra).
     apply Rabs_le. split;[change(IZR(-2147483648)) with (-(IZR 2147483648))%R in Hz2;lra|lra]. }
 assert (Ht:(Rabs(round radix2 fexp32(round_mode mode_NE)(IZR z))<bpow radix2 128)%R).
 { assert ((bpow radix2 31<bpow radix2 128)%R) by (apply bpow_lt;lia). lra. }
 rewrite Rlt_bool_true in H by exact Ht. tauto.
Qed.
Lemma qs8_scvtf_nonnan : forall z,isnan(nl_scvtf(w32 z))=false.
Proof.
 intro z. unfold nl_scvtf.
 assert (Hz:-2147483648<=NeonLib.s32(w32 z)<=2147483647).
 { unfold NeonLib.s32,w32. pose proof(Z.mod_pos_bound z 4294967296 ltac:(lia)).
   destruct(z mod 4294967296 <? 2147483648) eqn:E;[apply Z.ltb_lt in E|apply Z.ltb_ge in E];lia. }
 pose proof(qs8_normalize_finite _ Hz) as H.
 apply Bool.not_true_is_false. intro E. apply isnan_is_nan_iff in E.
 destruct (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (NeonLib.s32(w32 z)) 0 false);discriminate.
Qed.
Print Assumptions qs8_scvtf_nonnan.
