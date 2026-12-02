From Coq Require Import ZArith Lia.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C34 Require Import Model NeonLane.
Local Open Scope Z_scope.
Lemma unsigned_cell_agree : forall x, u8 x = NeonLib.w8 x.
Proof. reflexivity. Qed.
Lemma unsigned_cell_small : forall x, 0 <= x <= 255 -> u8 x = x.
Proof. intros; unfold u8; apply Z.mod_small; lia. Qed.
Lemma signed16_cell_agree : forall x, RvvModel.s16 (u16 x) = NeonLib.s16 (NeonLib.w16 x).
Proof. intros; unfold RvvModel.s16, u16, NeonLib.s16, NeonLib.w16; rewrite Z.mod_mod by lia; reflexivity. Qed.
Lemma integers_agree_all_cells : forall x zp, 0 <= zp <= 255 -> cvt_neon_int x zp = cvt_int x zp.
Proof.
 intros x zp Hz. unfold cvt_neon_int, cvt_int.
 rewrite signed16_cell_agree, (unsigned_cell_small zp Hz).
 unfold NeonLib.w16. rewrite Z.add_mod_idemp_l by lia.
 replace (-zp + NeonLib.w8 x) with (NeonLib.w8 x-zp) by ring. reflexivity.
Qed.
Lemma rvv_int_bound_all_cells : forall x zp, 0 <= zp <= 255 -> -255 <= cvt_int x zp <= 255.
Proof.
 intros x zp Hz. unfold cvt_int. rewrite (unsigned_cell_small zp Hz).
 pose proof (Z.mod_pos_bound x 256 ltac:(lia)) as Hx. fold (u8 x) in Hx.
 rewrite RvvModel.s16_u16_small by lia. lia.
Qed.
Lemma converted_bits_agree_all_cells : forall x zp, 0 <= zp <= 255 ->
 nl_scvtf (NeonLib.w32 (cvt_neon_int x zp)) =
 RvvModel.bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (cvt_int x zp) 0 false).
Proof.
 intros x zp Hz. unfold nl_scvtf.
 rewrite integers_agree_all_cells by assumption.
 rewrite s32_w32 by (pose proof (rvv_int_bound_all_cells x zp Hz); lia).
 reflexivity.
Qed.
Print Assumptions converted_bits_agree_all_cells.
