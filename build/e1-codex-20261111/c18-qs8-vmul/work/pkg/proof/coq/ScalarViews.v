From Coq Require Import ZArith Reals Lia Lra.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import RvvFacts KernelModel ToleranceStructure.
Local Open Scope Z_scope.
Lemma qs8_neon_wrap32 : forall x,-2147483648<=x<=2147483647 ->NeonLib.s32(w32 x)=x.
Proof. intros. unfold NeonLib.s32,w32. apply(qs8_signed_mod x 4294967296 2147483648);lia. Qed.
Lemma qs8_neon_wrap16 : forall x,-32768<=x<=32767 ->NeonLib.s16(w16 x)=x.
Proof. intros. unfold NeonLib.s16,w16. apply(qs8_signed_mod x 65536 32768);lia. Qed.
Lemma qs8_neon_wrap8 : forall x,-128<=x<=127 ->NeonLib.s8(w8 x)=x.
Proof. intros. unfold NeonLib.s8,w8. apply(qs8_signed_mod x 256 128);lia. Qed.
Lemma qs8_sat_bounds : forall lo hi x,lo<=hi ->lo<=NeonLib.sat lo hi x<=hi.
Proof. intros;unfold NeonLib.sat;lia. Qed.
Lemma qs8_clip_sat : forall lo hi L H x,L<=lo<=H ->L<=hi<=H ->
 clip8 lo hi(NeonLib.sat L H x)=clip8 lo hi x.
Proof.
 intros. unfold clip8,NeonLib.sat.
 repeat match goal with
 | |- context[Z.min ?a ?b]=>destruct(Z.min_spec a b)as[[? ->]|[? ->]]
 | |- context[Z.max ?a ?b]=>destruct(Z.max_spec a b)as[[? ->]|[? ->]]
 end;lia.
Qed.
Lemma qs8_neon_narrow_view : forall q oz lo hi,-128<=lo<=127 ->-128<=hi<=127 ->
 Z.min(Z.max(NeonLib.s8(nl_qmovn_s16(nl_qmovn_s32(w32(NeonLib.sat(-2147483648)2147483647(q-(1262485504-oz)))))))lo)hi=
 clip8 lo hi(q-1262485504+oz).
Proof.
 intros. unfold nl_qmovn_s16,nl_qmovn_s32.
 rewrite qs8_neon_wrap32 by(apply qs8_sat_bounds;lia).
 rewrite qs8_neon_wrap16 by(apply qs8_sat_bounds;lia).
 rewrite qs8_neon_wrap8 by(apply qs8_sat_bounds;lia).
 change(clip8 lo hi(NeonLib.sat(-128)127(NeonLib.sat(-32768)32767(NeonLib.sat(-2147483648)2147483647(q-(1262485504-oz)))))=clip8 lo hi(q-1262485504+oz)).
 rewrite !qs8_clip_sat by lia. f_equal;lia.
Qed.
Lemma qs8_rvv_wrap16 : forall x,-32768<=x<=32767 ->RvvModel.s16(u16 x)=x.
Proof. intros;unfold RvvModel.s16,u16;rewrite Z.mod_mod by lia. apply(qs8_signed_mod x 65536 32768);lia. Qed.
Lemma qs8_rvv_clip8 : forall x, RvvModel.s8(rv_clip16_8(u16(clampZ(-32768)32767 x))0 2)=NeonLib.sat(-128)127(NeonLib.sat(-32768)32767 x).
Proof.
 intro x. unfold rv_clip16_8,rv_round. cbn zeta. change(0 mod 16)with 0. rewrite Z.eqb_refl.
 rewrite qs8_rvv_wrap16 by(unfold clampZ;lia).
 rewrite qs8_s8_u8.
 replace(clampZ(-32768)32767 x)with(NeonLib.sat(-32768)32767 x)by(unfold clampZ,NeonLib.sat;rewrite Z.min_comm;reflexivity).
 replace(clampZ(-128)127(NeonLib.sat(-32768)32767 x))with(NeonLib.sat(-128)127(NeonLib.sat(-32768)32767 x))by(unfold clampZ;unfold NeonLib.sat at 1;rewrite(Z.min_comm 127 _);reflexivity).
 apply qs8_s8_id;apply qs8_sat_bounds;lia.
Qed.
Print Assumptions qs8_neon_narrow_view.
Lemma qs8_rvv_finite_narrow : forall f,Binary.is_finite 24 128 f=true ->
 RvvModel.s8(rv_clip16_8(rv_fcvt_x_f16(RvvModel.bits32 f))0 2)=NeonLib.sat(-128)127(NeonLib.sat(-32768)32767(f2z_rne f)).
Proof.
 intros f Hf. unfold rv_fcvt_x_f16.
 change(RvvModel.of32(RvvModel.bits32 f))with(NeonLib.of32(NeonLib.bits32 f)).
 rewrite NeonLib.of32_bits32. destruct f;try discriminate;apply qs8_rvv_clip8.
Qed.
Lemma qs8_rvv_narrow_view : forall f lo hi,Binary.is_finite 24 128 f=true ->-128<=lo<=127 ->-128<=hi<=127 ->
 Z.min(Z.max(RvvModel.s8(rv_clip16_8(rv_fcvt_x_f16(RvvModel.bits32 f))0 2))lo)hi=clip8 lo hi(f2z_rne f).
Proof.
 intros. rewrite qs8_rvv_finite_narrow by assumption.
 change(clip8 lo hi(NeonLib.sat(-128)127(NeonLib.sat(-32768)32767(f2z_rne f)))=clip8 lo hi(f2z_rne f)).
 rewrite !qs8_clip_sat by lia. reflexivity.
Qed.
Print Assumptions qs8_rvv_narrow_view.
