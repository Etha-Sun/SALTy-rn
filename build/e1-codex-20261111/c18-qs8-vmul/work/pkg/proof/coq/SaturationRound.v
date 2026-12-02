From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From Qs8Model Require Import NumericOps RoundBounds MagicBits NeonConstants RvvRound ToleranceStructure CentralRound FloatEncoding.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma qs8_clip_saturated : forall lo hi a b,-128<=lo<=127 ->-128<=hi<=127 ->
 ((a<= -128 /\ b<= -128) \/ (127<=a /\127<=b)) ->clip8 lo hi a=clip8 lo hi b.
Proof.
 intros lo hi a b Hlo Hhi [[Ha Hb]|[Ha Hb]];unfold clip8.
 - rewrite !Z.max_r by lia;reflexivity.
 - rewrite !Z.max_l by lia. rewrite !Z.min_r by lia. reflexivity.
Qed.
Theorem qs8_clipped_numeric : forall x y z oz lo hi,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->Binary.is_finite 24 128 z=true ->
 Binary.B2R 24 128 z=IZR oz ->-128<=oz<=127 ->-128<=lo<=127 ->-128<=hi<=127 ->
 (Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y)<=16777216)%R ->
 let u:=fp32_mul x y in let v:=fp32_add u qm_magic in
 let w:=Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z in
 Z.abs(clip8 lo hi(NeonLib.s32(NeonLib.bits32 v)-1262485504+oz)-clip8 lo hi(f2z_rne w))<=1.
Proof.
 intros x y z oz lo hi Hx Hy Hz Hoz Hozr Hlo Hhi Ht. cbv zeta.
 destruct(Rle_dec(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y))512)as[Hc|Hc].
 - apply clipping_nonexpansive. apply qs8_central_numeric;assumption.
 - assert(HT:(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y)<=bpow radix2 24)%R)by exact Ht.
   destruct(qs8_mul_real x y 24 Hx Hy ltac:(lia) HT)as[Hu Huf].
   pose proof(qs8_round_bounded _ 24 ltac:(lia) HT)as Hub. rewrite <-Hu in Hub.
   apply qs8_abs_bounds in Hub. change(-16777216<=Binary.B2R 24 128(fp32_mul x y)<=16777216)%R in Hub.
   assert(HTV:(Rabs(Binary.B2R 24 128(fp32_mul x y)+Binary.B2R 24 128 qm_magic)<=bpow radix2 25)%R).
   { rewrite qs8_magic_real. change(Rabs(Binary.B2R 24 128(fp32_mul x y)+12582912)<=33554432)%R. apply Rabs_le;lra. }
   destruct(qs8_add_real (fp32_mul x y) qm_magic 25 Huf qs8_magic_finite ltac:(lia) HTV)as[Hv Hvf].
   assert(Hzr:(-128<=Binary.B2R 24 128 z<=127)%R).
   { rewrite Hoz. change(IZR(-128)<=IZR oz<=IZR 127)%R. split;apply IZR_le;lia. }
   assert(HTW:(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 z)<=bpow radix2 25)%R).
   { apply qs8_abs_bounds in Ht. change(Rabs(Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 z)<=33554432)%R. apply Rabs_le;lra. }
   destruct(qs8_fma_real x y z 25 Hx Hy Hz ltac:(lia) HTW)as[Hw Hwf].
   pose proof(qs8_round_error_power _ 24 ltac:(lia) HT)as Heu.
   pose proof(qs8_round_error_power _ 25 ltac:(lia) HTV)as Hev.
   pose proof(qs8_round_error_power _ 25 ltac:(lia) HTW)as Hew.
   pose proof(qs8_f2z_nearest _ Hwf)as Her.
   rewrite <-Hu in Heu. rewrite <-Hv in Hev. rewrite <-Hw in Hew.
   rewrite qs8_magic_real in Hev.
   apply qs8_abs_bounds in Heu. apply qs8_abs_bounds in Hev. apply qs8_abs_bounds in Hew. apply qs8_abs_bounds in Her.
   change(bpow radix2(24-24))with 1%R in Heu. change(bpow radix2(25-24))with 2%R in Hev,Hew.
   assert(Hsat:clip8 lo hi(NeonLib.s32(NeonLib.bits32(fp32_add(fp32_mul x y)qm_magic))-1262485504+oz)=
    clip8 lo hi(f2z_rne(Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z))).
   { apply qs8_clip_saturated;try assumption.
     unfold Rabs in Hc. destruct(Rcase_abs(Binary.B2R 24 128 x*Binary.B2R 24 128 y))as[Hneg|Hpos].
     - left. assert(HN:NeonLib.s32(NeonLib.bits32(fp32_add(fp32_mul x y)qm_magic))-1262485504<= -256).
       { apply(proj1(qs8_magic_thresholds _ Hvf));lra. }
       split;[lia|]. apply le_IZR. change(IZR(f2z_rne(Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z))<=IZR(-128))%R. lra.
     - right. assert(HN:256<=NeonLib.s32(NeonLib.bits32(fp32_add(fp32_mul x y)qm_magic))-1262485504).
       { apply(proj2(qs8_magic_thresholds _ Hvf));lra. }
       split;[lia|]. apply le_IZR. change(IZR 127<=IZR(f2z_rne(Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z)))%R. lra. }
   rewrite Hsat,Z.sub_diag,Z.abs_0;lia.
Qed.
Print Assumptions qs8_clipped_numeric.
