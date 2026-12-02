From Coq Require Import ZArith Lia Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel RvvNan.
From C33 Require Import Model NeonLane Numeric FloatBridge.
Local Open Scope Z_scope.
Definition observed (a b : fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).
Lemma self_nonnan_eq : forall x, Binary.is_nan 24 128 x = false -> fp32_eq x x.
Proof.
 intros x H.
 destruct x as [s|s|s p h|s m e h]; try discriminate;
 try (destruct s; reflexivity).
 unfold fp32_eq, fp32_compare. rewrite Binary.Bcompare_correct by reflexivity.
 rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.
Lemma nan_eqv_observed : forall a b, 0 <= a -> 0 <= b -> nan_eqv a b -> observed (RvvModel.of32 a) (RvvModel.of32 b).
Proof.
 intros a b Ha Hb [He|[HNa HNb]].
 - subst b. destruct (Binary.is_nan 24 128 (RvvModel.of32 a)) eqn:E.
   + right; split; assumption.
   + left; apply self_nonnan_eq; assumption.
 - right; split; apply isnan32_is_nan; assumption.
Qed.
Lemma cvt_bits_related : forall sw x zp sc, -128 <= zp <= 127 ->
 nan_eqv (cvt_neon_lane sw x zp sc)
 (rv_fmul (RvvModel.bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (cvt_int x zp) 0 false)) (RvvModel.bits32 sc)).
Proof.
 intros sw x zp sc Hz. unfold cvt_neon_lane.
 rewrite converted_bits_agree_all_cells by assumption.
 destruct sw; [apply nl_rv_mul_swap_related|apply nl_rv_mul_related].
Qed.
Lemma cvt_neon_lane_nonnegative : forall sw x zp sc, 0 <= cvt_neon_lane sw x zp sc.
Proof.
 intros sw x zp sc. unfold cvt_neon_lane, nl_scvtf.
 destruct sw; apply nl_mul_nonnegative.
Qed.
Theorem all_cell_lane_equivalence : forall sw x zp sc, -128 <= zp <= 127 ->
 observed (NeonLib.of32 (cvt_neon_lane sw x zp sc)) (cvt_lane x zp sc).
Proof.
 intros sw x zp sc Hz. unfold cvt_lane.
 apply nan_eqv_observed.
 - apply cvt_neon_lane_nonnegative.
 - unfold rv_fmul. exact (proj1 (RvvModel.bits32_range _)).
 - apply cvt_bits_related; assumption.
Qed.
Print Assumptions all_cell_lane_equivalence.
