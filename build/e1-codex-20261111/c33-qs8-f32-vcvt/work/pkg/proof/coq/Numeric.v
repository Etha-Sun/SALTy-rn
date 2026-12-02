From Coq Require Import ZArith Lia.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C33 Require Import Model NeonLane.
Local Open Scope Z_scope.
Lemma rv_s8_small : forall x, -128 <= x <= 127 -> RvvModel.s8 x = x.
Proof.
 intros x H. change (NeonLib.s8 (NeonLib.w8 x) = x).
 apply s8_w8; lia.
Qed.
Lemma rv_s8_u8_small : forall x, -128 <= x <= 127 -> RvvModel.s8 (u8 x) = x.
Proof.
 intros x H. unfold RvvModel.s8, u8. rewrite Z.mod_mod by lia.
 change (RvvModel.s8 x = x). apply rv_s8_small; assumption.
Qed.
Lemma rvv_int_exact : forall x zp, -128 <= x <= 127 -> -128 <= zp <= 127 ->
 cvt_int x zp = x-zp.
Proof.
 intros x zp Hx Hz. unfold cvt_int.
 rewrite rv_s8_u8_small, rv_s8_small by assumption.
 apply RvvModel.s16_u16_small; lia.
Qed.
Lemma neon_int_exact : forall x zp, -128 <= x <= 127 -> -128 <= zp <= 127 ->
 cvt_neon_int x zp = x-zp.
Proof.
 intros x zp Hx Hz. unfold cvt_neon_int.
 rewrite (s16_w16 (-zp)) by lia.
 rewrite (s8_w8 x) by lia.
 rewrite s16_w16 by lia. lia.
Qed.
Lemma converted_bits_agree : forall x zp,
 -128 <= x <= 127 -> -128 <= zp <= 127 ->
 nl_scvtf (NeonLib.w32 (cvt_neon_int x zp)) =
 RvvModel.bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (cvt_int x zp) 0 false).
Proof.
 intros x zp Hx Hz. unfold nl_scvtf.
 rewrite neon_int_exact, rvv_int_exact by assumption.
 rewrite s32_w32 by lia. reflexivity.
Qed.
Print Assumptions converted_bits_agree.
Lemma signed_cell_agree : forall x, RvvModel.s8 (u8 x) = NeonLib.s8 (NeonLib.w8 x).
Proof. intros; unfold RvvModel.s8, u8, NeonLib.s8, NeonLib.w8; rewrite Z.mod_mod by lia; reflexivity. Qed.
Lemma signed16_cell_agree : forall x, RvvModel.s16 (u16 x) = NeonLib.s16 (NeonLib.w16 x).
Proof. intros; unfold RvvModel.s16, u16, NeonLib.s16, NeonLib.w16; rewrite Z.mod_mod by lia; reflexivity. Qed.
Lemma integers_agree_all_cells : forall x zp, -128 <= zp <= 127 -> cvt_neon_int x zp = cvt_int x zp.
Proof.
 intros x zp Hz. unfold cvt_neon_int, cvt_int.
 rewrite signed16_cell_agree, signed_cell_agree, rv_s8_small by assumption.
 rewrite (s16_w16 (-zp)) by lia.
 replace (-zp + NeonLib.s8 (NeonLib.w8 x)) with (NeonLib.s8 (NeonLib.w8 x) - zp) by ring.
 reflexivity.
Qed.
Lemma rvv_int_bound_all_cells : forall x zp, -128 <= zp <= 127 -> -255 <= cvt_int x zp <= 255.
Proof.
 intros x zp Hz. unfold cvt_int. rewrite (rv_s8_small zp Hz).
 pose proof (RvvModel.s8_range (u8 x)) as Hx.
 rewrite RvvModel.s16_u16_small by lia. lia.
Qed.
Lemma converted_bits_agree_all_cells : forall x zp, -128 <= zp <= 127 ->
 nl_scvtf (NeonLib.w32 (cvt_neon_int x zp)) =
 RvvModel.bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (cvt_int x zp) 0 false).
Proof.
 intros x zp Hz. unfold nl_scvtf.
 rewrite integers_agree_all_cells by assumption.
 rewrite s32_w32 by (pose proof (rvv_int_bound_all_cells x zp Hz); lia).
 reflexivity.
Qed.
Print Assumptions converted_bits_agree_all_cells.
