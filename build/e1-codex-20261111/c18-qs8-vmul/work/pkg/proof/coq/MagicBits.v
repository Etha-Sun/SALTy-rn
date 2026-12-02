From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Lemma qs8_magic_bits_local : forall f:fp32,
 Binary.is_finite 24 128 f=true ->
 (8388608<=Binary.B2R 24 128 f<16777216)%R ->
 Binary.B2R 24 128 f=IZR(NeonLib.s32(NeonLib.bits32 f)-1262485504+12582912).
Proof.
 intros f Hf Hr. destruct f as [s|s|s pl Hpl|s m e Hb];try discriminate.
 - cbn in Hr. lra.
 - pose proof(@BinarySingleNaN.canonical_bounded 24 128 s m e Hb) as HC.
   change(SpecFloat.fexp 24 128)with fexp32 in HC.
   unfold canonical,cexp in HC.
   assert(Hmag:(mag radix2(F2R(Float radix2(cond_Zopp s(Zpos m))e)):Z)=24%Z).
   { apply mag_unique_pos. change(8388608<=F2R(Float radix2(cond_Zopp s(Zpos m))e)<16777216)%R.
     exact Hr. }
   rewrite Hmag in HC. change(fexp32 24)with 0 in HC. cbn in HC. subst e.
   destruct s.
   + unfold Binary.B2R,B2R,F2R in Hr. cbn in Hr.
     assert(Hp:(0<IZR(Zpos m))%R) by(apply IZR_lt;lia). change(IZR(Z.neg m))with(IZR(-(Zpos m))) in Hr;rewrite opp_IZR in Hr;nra.
   + change(8388608<=IZR(Zpos m)*1<16777216)%R in Hr. rewrite Rmult_1_r in Hr.
     assert(Hm:8388608<=Zpos m<16777216).
     { split;[apply le_IZR|apply lt_IZR];tauto. }
     change (IZR(Zpos m)*1=IZR(NeonLib.s32(if Z.leb 0(Zpos m-8388608) then 1258291200+(Zpos m-8388608) else Zpos m)-1262485504+12582912))%R.
     assert(E:(0 <=? Zpos m-8388608)=true) by(apply Z.leb_le;lia);rewrite E.
     unfold NeonLib.s32. assert(E2:(1258291200+(Zpos m-8388608) <? 2147483648)=true) by(apply Z.ltb_lt;lia);rewrite E2.
     replace(1258291200+(Zpos m-8388608)-1262485504+12582912) with(Zpos m) by ring. rewrite Rmult_1_r. reflexivity.
     Qed.
Print Assumptions qs8_magic_bits_local.
