From Coq Require Import ZArith Lia List.
From compcert.lib Require Import Coqlib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model SemanticFacts LaneBridge.
Import ListNotations. Local Open Scope Z_scope.

Lemma rv_s8_old : forall x, RvvModel.s8 x=signed_last_nbits x 8.
Proof. intro x. change(NeonLib.s8(NeonLib.w8 x)=signed_last_nbits x 8). apply s8_wrap_old. Qed.
Lemma rv_s16_old : forall x, RvvModel.s16 x=qcv_s16 x.
Proof. intro x. change(NeonLib.s16(NeonLib.w16 x)=qcv_s16 x). apply s16_wrap_old. Qed.
Lemma rv_s8_id : forall x,-128<=x<=127 -> RvvModel.s8 x=x.
Proof. intros. rewrite rv_s8_old. apply signed_last_nbits_eq;[lia|]. change(-128<=x<128). lia. Qed.
Lemma rv_s16_id : forall x,-32768<=x<=32767 -> RvvModel.s16 x=x.
Proof. intros. rewrite rv_s16_old. apply qcv_s16_id. lia. Qed.
Lemma rv_u8_idem : forall x,RvvModel.s8(RvvModel.u8 x)=RvvModel.s8 x.
Proof. intros. unfold RvvModel.s8,RvvModel.u8. rewrite Z.mod_mod by lia. reflexivity. Qed.
Lemma rv_neg_sub : forall x z, RvvModel.u16(0-RvvModel.u16(x-z))=RvvModel.u16(z-x).
Proof.
 intros. unfold RvvModel.u16. replace (z-x) with (0-(x-z)) by lia.
 rewrite Zminus_mod. rewrite Z.mod_mod by lia.
 rewrite <- Zminus_mod. reflexivity.
Qed.
Lemma rv_shift7 : forall x,
 RvvModel.u16(Z.shiftl x (7 mod 16))=NeonLib.w16(x*128).
Proof.
 intro x. replace (7 mod 16) with 7 by reflexivity.
 rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.
Lemma rv_clamp_neon : forall lo hi x, clampZ lo hi x=NeonLib.sat lo hi x.
Proof. intros. unfold clampZ,NeonLib.sat. f_equal. apply Z.min_comm. Qed.

Lemma qcv_s16_mod16 : forall x,qcv_s16(x mod 65536)=qcv_s16 x.
Proof. intros. unfold qcv_s16,signed_last_nbits. change ((if zlt((x mod 65536)mod 65536)32768 then (x mod 65536)mod 65536 else (x mod 65536)mod 65536-65536)=(if zlt(x mod 65536)32768 then x mod 65536 else x mod 65536-65536)). rewrite Z.mod_mod by lia. reflexivity. Qed.
Lemma qcv_s16_mulmod16 : forall x y,qcv_s16((x mod 65536)*y)=qcv_s16(x*y).
Proof. intros. unfold qcv_s16,signed_last_nbits. change ((if zlt(((x mod 65536)*y)mod 65536)32768 then ((x mod 65536)*y)mod 65536 else ((x mod 65536)*y)mod 65536-65536)=(if zlt((x*y)mod 65536)32768 then (x*y)mod 65536 else (x*y)mod 65536-65536)). rewrite Z.mul_mod_idemp_l by lia. reflexivity. Qed.

Definition rv_fixed_formula x z pm nm o : Z :=
 let d:=RvvModel.u16(0-RvvModel.u16(RvvModel.s8(RvvModel.u8 x)-RvvModel.s8 z)) in
 let m:=if RvvModel.b2z(RvvModel.s8 z <? RvvModel.s8(RvvModel.u8 x)) =?0
         then RvvModel.u16(-nm) else RvvModel.u16(-pm) in
 let a:=rv_smul16 (RvvModel.u16(Z.shiftl d (7 mod 16))) m 0 in
 let y:=RvvModel.u16(clampZ (-32768)32767 (RvvModel.s16 a+RvvModel.s16 o)) in
 rv_clip16_8 y 0 0.

Theorem rv_fixed_formula_values : forall x z pm nm o,
 -128<=x<=127 -> -128<=z<=127 -> -128<=o<=127 ->
 rv_fixed_formula x z pm nm o=unsigned_last_nbits(qlr_neon_lane x z pm nm o)8.
Proof.
 intros x z pm nm o Hx Hz Ho. unfold rv_fixed_formula. cbv zeta.
 rewrite rv_u8_idem, (rv_s8_id x Hx),(rv_s8_id z Hz), rv_neg_sub,rv_shift7.
 unfold rv_smul16. rewrite rnu15_agrees.
 repeat rewrite rv_s16_old.
 unfold RvvModel.u16. fold NeonLib.w16.
 repeat rewrite s16_wrap_old.
 rewrite (qcv_s16_id o) by lia.
 unfold rv_clip16_8,rv_round. replace (0 mod 16) with 0 by reflexivity. cbn [Z.eqb].
 repeat rewrite rv_s16_old. fold NeonLib.w16.
 repeat rewrite s16_wrap_old.
 repeat rewrite rv_clamp_neon. repeat rewrite clip16_old.
 repeat rewrite signed16_sat.
 rewrite clip8_old.
 unfold qlr_neon_lane,qlr_selected_raw,qcv_subw,qcv_neon_lane,qcv_shl7,qcv_neon_add.
 rewrite qcv_seed_equiv,qrd_formula.
 rewrite (qcv_s16_id z) by lia.
 rewrite (qcv_s16_id(z-x)) by lia.
 rewrite (qcv_s16_id o) by lia.
 unfold NeonLib.w16. repeat rewrite qcv_s16_mod16.
 repeat rewrite qcv_s16_mulmod16.
 repeat rewrite signed16_sat.
 unfold qcv_subw. rewrite (qcv_s16_id(z-x)) by lia.
 assert(Hc:(z <? x)=(z-x <? 0)) by (destruct(Z.ltb_spec0 z x);destruct(Z.ltb_spec0(z-x)0);try lia;reflexivity).
 rewrite Hc. unfold RvvModel.b2z. destruct(Z.ltb(z-x)0); cbn [Z.eqb]; repeat rewrite qcv_s16_mod16; reflexivity.
Qed.
Print Assumptions rv_fixed_formula_values.
