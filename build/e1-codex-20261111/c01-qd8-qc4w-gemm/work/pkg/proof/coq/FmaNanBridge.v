From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq.IEEE754 Require Import Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Require Import FloatBridge Observation.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Local Open Scope Z_scope.

Lemma neon_fma_nan : forall a x y,
 0<=a ->0<=x ->0<=y ->
 (N.isnan a=true \/ N.isnan x=true \/ N.isnan y=true) ->
 R.isnan32 (N.nl_fma a x y)=true.
Proof.
 intros a x y Ha Hx Hy H. unfold N.nl_fma.
 destruct (N.issnan a) eqn:Sa.
 { apply quiet_is_nan;[assumption|apply issnan_implies_nan;assumption]. }
 destruct (N.issnan x) eqn:Sx.
 { apply quiet_is_nan;[assumption|apply issnan_implies_nan;assumption]. }
 destruct (N.issnan y) eqn:Sy.
 { apply quiet_is_nan;[assumption|apply issnan_implies_nan;assumption]. }
 destruct (andb (N.isnan a) (orb (andb (N.isinf x) (N.iszero y)) (andb (N.iszero x) (N.isinf y)))) eqn:Ebad.
 { reflexivity. }
 destruct (N.isnan a) eqn:Na.
 { rewrite <- nan_tests_same by assumption;assumption. }
 destruct (N.isnan x) eqn:Nx.
 { rewrite <- nan_tests_same by assumption;assumption. }
 destruct (N.isnan y) eqn:Ny.
 { rewrite <- nan_tests_same by assumption;assumption. }
 intuition discriminate.
Qed.
Lemma float_fma_nan_operand : forall fa fx fy,
 (Binary.is_nan 24 128 fa=true \/ Binary.is_nan 24 128 fx=true \/ Binary.is_nan 24 128 fy=true) ->
 Binary.is_nan 24 128
  (Binary.Bfma 24 128 eq_refl eq_refl R.rv_nan3 BinarySingleNaN.mode_NE fx fy fa)=true.
Proof.
 intros fa fx fy [H|[H|H]].
 - destruct fa;try discriminate H;destruct fx;destruct fy;reflexivity.
 - destruct fx;try discriminate H;destruct fy;destruct fa;reflexivity.
 - destruct fy;try discriminate H;destruct fx;destruct fa;reflexivity.
Qed.
Lemma rvv_fma_nan : forall a x y,
 0<=a ->0<=x ->0<=y ->
 (N.isnan a=true \/ N.isnan x=true \/ N.isnan y=true) ->
 R.isnan32 (R.rv_ffma x y a)=true.
Proof.
 intros a x y Ha Hx Hy H. unfold R.rv_ffma. apply RN.nan_bits_isnan32.
 apply float_fma_nan_operand. destruct H as [H|[H|H]].
 - left;apply RN.isnan32_is_nan;[assumption|rewrite <- nan_tests_same by assumption;exact H].
 - right;left;apply RN.isnan32_is_nan;[assumption|rewrite <- nan_tests_same by assumption;exact H].
 - right;right;apply RN.isnan32_is_nan;[assumption|rewrite <- nan_tests_same by assumption;exact H].
Qed.
Theorem fma_nan_bridge : forall a x y,
 0<=a ->0<=x ->0<=y ->
 (N.isnan a=true \/ N.isnan x=true \/ N.isnan y=true) ->
 lane_related (N.nl_fma a x y) (R.rv_ffma x y a).
Proof. intros;right;split;[apply neon_fma_nan|apply rvv_fma_nan];assumption. Qed.
Print Assumptions fma_nan_bridge.
