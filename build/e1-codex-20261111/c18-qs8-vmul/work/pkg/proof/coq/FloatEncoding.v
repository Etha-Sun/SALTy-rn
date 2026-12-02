From Coq Require Import ZArith Reals Lia Lra Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Lemma qs8_finite_components : forall m e,SpecFloat.bounded 24 128 m e=true ->
 1<=Zpos m<16777216 /\ -149<=e<=104 /\ (0<=e ->8388608<=Zpos m) /\ (Zpos m<8388608 ->e= -149).
Proof.
 intros m e Hb. unfold SpecFloat.bounded,SpecFloat.canonical_mantissa in Hb.
 apply andb_true_iff in Hb. destruct Hb as[HC HE]. apply Zeq_bool_eq in HC. apply Zle_bool_imp_le in HE.
 rewrite Zpos_digits2_pos in HC. change(Z.max(Zdigits radix2(Zpos m)+e-24)(-149)=e) in HC.
 assert(Hd:Zdigits radix2(Zpos m)<=24) by lia.
 assert(Hm:Zpos m<16777216).
 { change(Zpos m<2^24). replace(Zpos m)with(Z.abs(Zpos m))by reflexivity. exact (Zpower_gt_Zdigits radix2 24 (Zpos m) Hd). }
 assert(Hlo:Zpos m<8388608 ->Zdigits radix2(Zpos m)<=23).
 { intro H. exact (Zdigits_le_Zpower radix2 23 (Zpos m) H). }
 repeat split;try lia.
Qed.
Lemma qs8_finite_encoding : forall s m e (Hb:SpecFloat.bounded 24 128 m e=true),
 NeonLib.s32(NeonLib.bits32(Binary.B754_finite 24 128 s m e Hb))=
 (if 8388608<=?Zpos m then (e+150)*8388608+Zpos m-8388608 else Zpos m)-(if s then 2147483648 else 0).
Proof.
 intros s m e Hb. destruct(qs8_finite_components m e Hb) as[Hm[He[Hnormal Hsub]]].
 change(NeonLib.s32(if Z.leb 0(Zpos m-8388608) then Bits.join_bits 23 8 s(Zpos m-8388608)(e-(-149)+1) else Bits.join_bits 23 8 s(Zpos m)0)=(if 8388608<=?Zpos m then (e+150)*8388608+Zpos m-8388608 else Zpos m)-(if s then 2147483648 else 0)).
 assert(E:(0<=?Zpos m-8388608)=(8388608<=?Zpos m)) by(apply Bool.eq_true_iff_eq;rewrite !Z.leb_le;lia).
 rewrite E. replace(e-(-149)+1)with(e+150)by lia.
 unfold Bits.join_bits. rewrite !Z.shiftl_mul_pow2 by lia.
 change(2^23)with 8388608. change(2^8)with 256.
 destruct(8388608<=?Zpos m)eqn:EM;[apply Z.leb_le in EM|apply Z.leb_gt in EM];destruct s;unfold NeonLib.s32;
 match goal with |- context[?n <? 2147483648] => destruct(n<?2147483648)eqn:ES;[apply Z.ltb_lt in ES|apply Z.ltb_ge in ES] end;lia.
Qed.
Print Assumptions qs8_finite_encoding.
Lemma qs8_finite_small : forall m e Hb,e<0 ->
 (Binary.B2R 24 128(Binary.B754_finite 24 128 false m e Hb)<8388608)%R.
Proof.
 intros m e Hb He. destruct(qs8_finite_components m e Hb)as[Hm _].
 change(IZR(Zpos m)*bpow radix2 e<8388608)%R.
 pose proof(bpow_le radix2 e (-1) ltac:(lia)) as Hp. change(bpow radix2(-1))with(/2)%R in Hp.
 assert(Hmr:(0<IZR(Zpos m)<16777216)%R).
 { change(IZR 0<IZR(Zpos m)<IZR 16777216)%R. split;apply IZR_lt;lia. } nra.
Qed.
Lemma qs8_finite_large : forall m e Hb,0<e ->
 (16777216<=Binary.B2R 24 128(Binary.B754_finite 24 128 false m e Hb))%R.
Proof.
 intros m e Hb He. destruct(qs8_finite_components m e Hb)as[Hm[Hee[Hnormal _]]].
 specialize(Hnormal ltac:(lia)). change(16777216<=IZR(Zpos m)*bpow radix2 e)%R.
 pose proof(bpow_le radix2 1 e ltac:(lia)) as Hp. change(bpow radix2 1)with 2%R in Hp.
 assert(Hmr:(8388608<=IZR(Zpos m))%R) by(change(IZR 8388608<=IZR(Zpos m))%R;apply IZR_le;lia). nra.
Qed.
Lemma qs8_finite_negative : forall m e Hb,
 (Binary.B2R 24 128(Binary.B754_finite 24 128 true m e Hb)<0)%R.
Proof.
 intros. change(IZR(Z.neg m)*bpow radix2 e<0)%R.
 change(IZR(Z.neg m))with(IZR(-(Zpos m))). rewrite opp_IZR.
 pose proof(bpow_gt_0 radix2 e). assert((0<IZR(Zpos m))%R)by(apply IZR_lt;lia). nra.
Qed.
Lemma qs8_magic_thresholds : forall f:fp32,Binary.is_finite 24 128 f=true ->
 ((Binary.B2R 24 128 f<=12582656)%R ->NeonLib.s32(NeonLib.bits32 f)-1262485504<= -256) /\
 ((12583168<=Binary.B2R 24 128 f)%R ->256<=NeonLib.s32(NeonLib.bits32 f)-1262485504).
Proof.
 intros f Hf. destruct f as[s|s|s pl Hp|s m e Hb];try discriminate.
 - destruct s;split;intro H.
   + change(-3409969152<= -256);lia.
   + change(12583168<=0)%R in H;lra.
   + change(-1262485504<= -256);lia.
   + change(12583168<=0)%R in H;lra.
 - rewrite qs8_finite_encoding. destruct(qs8_finite_components m e Hb)as[Hm[He[Hnormal Hsub]]].
   destruct s.
   + pose proof(qs8_finite_negative m e Hb) as Hr. split;intro H.
     * destruct(8388608<=?Zpos m)eqn:Em;[apply Z.leb_le in Em|apply Z.leb_gt in Em];lia.
     * lra.
   + destruct e as[|p|p].
     * specialize(Hnormal ltac:(lia)). assert(E:(8388608<=?Zpos m)=true)by(apply Z.leb_le;lia). rewrite E.
       change(Binary.B2R 24 128(Binary.B754_finite 24 128 false m 0 Hb))with(IZR(Zpos m)*1)%R.
       rewrite Rmult_1_r. split;intro H.
       -- change(IZR(Zpos m)<=IZR 12582656)%R in H. apply le_IZR in H. lia.
       -- change(IZR 12583168<=IZR(Zpos m))%R in H. apply le_IZR in H. lia.
     * pose proof(qs8_finite_large m (Zpos p) Hb ltac:(lia)) as Hr.
       split;intro H;[lra|]. specialize(Hnormal ltac:(lia)). assert(E:(8388608<=?Zpos m)=true)by(apply Z.leb_le;lia). rewrite E. lia.
     * pose proof(qs8_finite_small m (Zneg p) Hb ltac:(lia)) as Hr.
       split;intro H;[|lra]. destruct(8388608<=?Zpos m)eqn:Em;[apply Z.leb_le in Em|apply Z.leb_gt in Em];lia.
Qed.
Print Assumptions qs8_magic_thresholds.
