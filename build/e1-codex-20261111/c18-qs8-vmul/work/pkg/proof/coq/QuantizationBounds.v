From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From Qs8Model Require Import NeonNumbers.
Local Open Scope Z_scope.
Lemma qs8_small_integer_format : forall z,-65536<=z<=65536 ->generic_format radix2 fexp32(IZR z).
Proof.
 intros z Hz. apply(generic_format_F2R' radix2 fexp32 _ (Float radix2 z 0)).
 - unfold F2R;cbn;ring.
 - intro Hnz. unfold cexp.
   assert(Hmag:(mag radix2(IZR z)<=17)%Z).
   { apply mag_le_bpow.
     - exact Hnz.
     - change(Rabs(IZR z)<131072)%R.
       apply Rabs_lt. split.
       + change(-(131072))%R with(IZR(-131072)). apply IZR_lt;lia.
       + change 131072%R with(IZR 131072). apply IZR_lt;lia. }
   unfold fexp32,FLT_exp. cbn. apply Z.max_lub;lia.
Qed.
Lemma qs8_integer_conversion_exact : forall z,-65536<=z<=65536 ->
 Binary.B2R 24 128 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE z 0 false)=IZR z.
Proof.
 intros z Hz. pose proof(binary_normalize_correct 24 128 eq_refl eq_refl mode_NE z 0 false) as H.
 change(SpecFloat.fexp 24 128)with fexp32 in H.
 assert(E:F2R(Float radix2 z 0)=IZR z) by(unfold F2R;simpl;ring). rewrite E in H.
 rewrite round_generic in H;[|apply valid_rnd_round_mode|apply qs8_small_integer_format;assumption].
 rewrite Rlt_bool_true in H.
 - tauto.
 - assert(Hb:(Rabs(IZR z)<=65536)%R).
   { apply Rabs_le. change(IZR(-65536)<=IZR z<=IZR 65536)%R. split;apply IZR_le;lia. }
   assert ((65536 < bpow radix2 128)%R).
   { replace 65536%R with (bpow radix2 16) by reflexivity. apply bpow_lt;lia. } lra.
Qed.
Print Assumptions qs8_integer_conversion_exact.
