From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib.
From C03Bridge Require Import DomainAudit ClampObsBridge RvvAccBridge.
From C03Gemm Require Import GemmModel.
From FloatIndirect Require Import InputMapping.
Require Import RvvVector IgemmModel IgemmConditions.
Local Open Scope Z_scope.
Lemma vsl_small_exact : forall cap vf a,
 vsl_ok cap vf ->0<a<=cap ->vsl_app vf a=a.
Proof. intros cap vf a H B. specialize(H a ltac:(lia)). unfold vsetvl_rel in H. unfold vsl_app. lia. Qed.
Lemma vsl_large_exact : forall cap vf a,
 vsl_ok cap vf ->0<a ->2*cap<=a ->vsl_app vf a=cap.
Proof. intros cap vf a H A B. specialize(H a A). unfold vsetvl_rel in H. unfold vsl_app. lia. Qed.
Lemma align_depth_four : forall k,
 Z.land k (Z.lnot 3)=4*(k/4).
Proof.
 intros. change 3 with(Z.ones 2). rewrite <-Z.ldiff_land,Z.ldiff_ones_r by lia.
 rewrite Z.shiftl_mul_pow2,Z.shiftr_div_pow2 by lia. change ((k/4)*4=4*(k/4)). ring.
Qed.
Theorem rvv_igemm_fma_vec : forall K zero off entries refs blocks e d vl n col W C B T,
 0<K ->input_mapping K zero off entries refs blocks ->
 0<=e<Zlength refs ->0<=d<K ->
 rvv_acc_vec vl n (total_depth K refs) (e*K+d) col (flat_inputs blocks refs K) W C ->
 rvv_weights_vec vl n (total_depth K refs) (e*K+d) col W B ->
 rvv_acc_vec vl n (total_depth K refs) (e*K+d+1) col (flat_inputs blocks refs K) W
 (rv_vfmacc_vf_list vl C B (ibits (input_window blocks refs K e) d)++T).
Proof.
 intros. rewrite <-(flat_input_bits K zero off entries refs blocks e d)by assumption.
 apply fma_active_vec;assumption || nia.
Qed.
Theorem rvv_zero_entry_vec : forall n K zero off entries refs blocks W lo hi e col vl V,
 0<K ->input_mapping K zero off entries refs blocks ->0<=e<Zlength refs ->0<=col ->
 Znth e entries 0=zero ->igemm_nan_free n K zero entries refs blocks W lo hi ->
 rvv_acc_vec vl n (total_depth K refs) (e*K) col (flat_inputs blocks refs K) W V ->
 rvv_acc_vec vl n (total_depth K refs) ((e+1)*K) col (flat_inputs blocks refs K) W V.
Proof.
 intros n K zero off entries refs blocks W lo hi e col vl V HK HM HE HC HZ HD [HL [HV HO]].
 split;[exact HL|]. split;[exact HV|]. intros j Hj Hcol.
 eapply observed_trans with(b:=acc(e*K)(total_depth K refs)(col+j)(flat_inputs blocks refs K)W).
 - apply HV;exact Hj.
 - apply acc_range.
 - apply acc_range.
 - apply HO;assumption.
 - apply observed_sym. eapply zero_entry_skip_observed;try eassumption;lia.
Qed.
Print Assumptions align_depth_four.
Print Assumptions rvv_igemm_fma_vec.
Print Assumptions rvv_zero_entry_vec.
