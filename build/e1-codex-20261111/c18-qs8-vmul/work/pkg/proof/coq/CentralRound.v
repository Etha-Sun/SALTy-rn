From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From Qs8Model Require Import NumericOps RoundBounds MagicBits NeonConstants RvvRound ToleranceStructure.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma qs8_magic_real : Binary.B2R 24 128 qm_magic=12582912%R.
Proof. change(IZR 12582912*1=12582912)%R. cbn. ring. Qed.
Lemma qs8_magic_finite : Binary.is_finite 24 128 qm_magic=true.
Proof. reflexivity. Qed.
Lemma qs8_magic_round_error : forall x,(-1024<=x<=1024)%R ->
 (Rabs(round radix2 fexp32(round_mode mode_NE)(x+12582912)-(x+12582912))<=/2)%R.
Proof.
 intros x Hx.
 assert(V:Valid_exp fexp32) by(unfold fexp32;apply FLT_exp_valid;reflexivity).
 assert(Hmag:(mag radix2(x+12582912):Z)=24%Z).
 { apply mag_unique_pos. change(8388608<=x+12582912<16777216)%R;lra. }
 pose proof(error_le_half_ulp radix2 fexp32 (fun z=>negb(Z.even z))(x+12582912)) as H.
 rewrite ulp_neq_0 in H by lra. unfold cexp in H. rewrite Hmag in H.
 change(fexp32 24)with 0 in H. change(bpow radix2 0)with 1%R in H.
 change(round radix2 fexp32(round_mode mode_NE)(x+12582912))with(round radix2 fexp32(Znearest(fun z=>negb(Z.even z)))(x+12582912)). lra.
Qed.
Lemma qs8_magic_local_decode : forall u,
 Binary.is_finite 24 128 u=true ->(-1024<=Binary.B2R 24 128 u<=1024)%R ->
 let v:=fp32_add u qm_magic in
 Binary.is_finite 24 128 v=true /\
 (Rabs(IZR(NeonLib.s32(NeonLib.bits32 v)-1262485504)-Binary.B2R 24 128 u)<=/2)%R.
Proof.
 intros u Hu Hr. cbv zeta.
 assert(Hsum:(Rabs(Binary.B2R 24 128 u+Binary.B2R 24 128 qm_magic)<=bpow radix2 24)%R).
 { rewrite qs8_magic_real. change(Rabs(Binary.B2R 24 128 u+12582912)<=16777216)%R. apply Rabs_le;lra. }
 destruct(qs8_add_real u qm_magic 24 Hu qs8_magic_finite ltac:(lia) Hsum) as[Hv Hf].
 rewrite qs8_magic_real in Hv.
 pose proof(qs8_magic_round_error (Binary.B2R 24 128 u) Hr) as He.
 assert(Hvr:(8388608<=Binary.B2R 24 128(fp32_add u qm_magic)<16777216)%R).
 { rewrite Hv. unfold Rabs in He. destruct(Rcase_abs (round radix2 fexp32(round_mode mode_NE)(Binary.B2R 24 128 u+12582912)-(Binary.B2R 24 128 u+12582912)));lra. }
 pose proof(qs8_magic_bits_local (fp32_add u qm_magic) Hf Hvr) as Hdecode.
 split;[assumption|]. rewrite plus_IZR in Hdecode.
 change(IZR 12582912)with 12582912%R in Hdecode.
 rewrite <-Hv in He. replace(IZR(NeonLib.s32(NeonLib.bits32(fp32_add u qm_magic))-1262485504)-Binary.B2R 24 128 u)%R
 with(Binary.B2R 24 128(fp32_add u qm_magic)-(Binary.B2R 24 128 u+12582912))%R by lra. exact He.
Qed.
Print Assumptions qs8_magic_local_decode.
Lemma qs8_abs_bounds : forall x r:R,(Rabs x<=r)%R ->(-r<=x<=r)%R.
Proof. intros x r H;unfold Rabs in H;destruct(Rcase_abs x);lra. Qed.
Theorem qs8_central_numeric : forall x y z oz,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->Binary.is_finite 24 128 z=true ->
 Binary.B2R 24 128 z=IZR oz ->-128<=oz<=127 ->
 (Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y)<=512)%R ->
 let u:=fp32_mul x y in
 let v:=fp32_add u qm_magic in
 let w:=Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z in
 Z.abs(NeonLib.s32(NeonLib.bits32 v)-1262485504+oz-f2z_rne w)<=1.
Proof.
 intros x y z oz Hx Hy Hz Hoz Hozr Ht. cbv zeta.
 assert(HT:(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y)<=bpow radix2 9)%R) by exact Ht.
 destruct(qs8_mul_real x y 9 Hx Hy ltac:(lia) HT) as[Hu Huf].
 pose proof(qs8_round_bounded _ 9 ltac:(lia) HT) as Hub. rewrite <-Hu in Hub.
 assert(Hur:(-1024<=Binary.B2R 24 128(fp32_mul x y)<=1024)%R).
 { apply qs8_abs_bounds in Hub. change(-512<=Binary.B2R 24 128(fp32_mul x y)<=512)%R in Hub. lra. }
 destruct(qs8_magic_local_decode (fp32_mul x y) Huf Hur) as[Hv Hne].
 assert(Hzr:(-128<=Binary.B2R 24 128 z<=127)%R).
 { rewrite Hoz. change(IZR(-128)<=IZR oz<=IZR 127)%R. split;apply IZR_le;lia. }
 assert(HTZ:(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 z)<=bpow radix2 10)%R).
 { apply qs8_abs_bounds in Ht. change(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 z)<=1024)%R. apply Rabs_le;lra. }
 destruct(qs8_fma_real x y z 10 Hx Hy Hz ltac:(lia) HTZ) as[Hw Hwf].
 pose proof(qs8_f2z_nearest _ Hwf) as Hrv.
 pose proof(qs8_round_error_power _ 9 ltac:(lia) HT) as Heu.
 pose proof(qs8_round_error_power _ 10 ltac:(lia) HTZ) as Hew.
 rewrite <-Hu in Heu. rewrite <-Hw in Hew.
 apply qs8_abs_bounds in Heu. apply qs8_abs_bounds in Hew.
 eapply nearest_targets_close;[exact Hne|exact Hrv|].
 rewrite Hw,Hu. rewrite Hu in Heu. rewrite Hw in Hew. rewrite Hoz in Hew.
 change(bpow radix2(9-24))with(/32768)%R in Heu.
 change(bpow radix2(10-24))with(/16384)%R in Hew.
 rewrite Hoz. apply Rabs_def1;lra.
Qed.
Print Assumptions qs8_central_numeric.
