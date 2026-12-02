From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib.
From C03Bridge Require Import DomainAudit RvvAccBridge.
From C03Bridge Require Import RepairBridge ClampBridge ClampObsBridge.
From C03Gemm Require Import GemmModel OutputLogic.
Import ListNotations.
Local Open Scope Z_scope.

(* Only the active prefix is observed. The unified contracts allow arbitrary
   tail cells, so no validity/equality requirement is imposed on that tail. *)
Definition active_valid (vl:Z) (V:list Z) :=
  forall j,0<=j<vl -> 0<=Znth j V 0<4294967296.
Definition rvv_acc_vec (vl n k d col:Z) (A W:list fp32) (V:list Z) :=
  0<=vl<=Zlength V /\ active_valid vl V /\
  forall j,0<=j<vl -> col+j<n ->
  observed_bits (Znth j V 0) (acc d k (col+j) A W).
Definition rvv_weights_vec (vl n k d col:Z) (W:list fp32) (V:list Z) :=
  0<=vl<=Zlength V /\ active_valid vl V /\
  forall j,0<=j<vl ->col+j<n ->Znth j V 0=wbits W k (col+j) d.

Lemma active_app_prefix : forall vl (P T:list Z),0<=vl ->Zlength P=vl ->
 forall j,0<=j<vl ->Znth j (P++T) 0=Znth j P 0.
Proof.
 intros vl P T Hv HL j Hj. unfold Znth. rewrite app_nth1;[reflexivity|].
 rewrite Zlength_correct in HL. lia.
Qed.

Lemma fma_prefix_length : forall vl C B x,0<=vl ->
 Zlength(rv_vfmacc_vf_list vl C B x)=vl.
Proof. intros. unfold rv_vfmacc_vf_list,vmap2. apply Zlength_vgen;assumption. Qed.

Theorem fma_active_vec : forall vl n k d col A W C B T,
 0<=d -> rvv_acc_vec vl n k d col A W C ->
 rvv_weights_vec vl n k d col W B ->
 rvv_acc_vec vl n k (d+1) col A W
   (rv_vfmacc_vf_list vl C B (ibits A d)++T).
Proof.
 intros vl n k d col A W C B T Hd [HC [CV CO]] [HB [BV BO]].
 assert(HLen:Zlength(rv_vfmacc_vf_list vl C B (ibits A d))=vl)
   by (apply fma_prefix_length;lia).
 split;[rewrite Zlength_app,HLen;pose proof(Zlength_nonneg T);lia|].
 split.
 - intros j Hj. rewrite (active_app_prefix vl _ T ltac:(lia) HLen j Hj).
   unfold rv_vfmacc_vf_list,vmap2. rewrite Znth_vgen by assumption.
   unfold rv_ffma. apply NeonLib.bits32_range.
 - intros j Hj Act. rewrite (active_app_prefix vl _ T ltac:(lia) HLen j Hj).
   unfold rv_vfmacc_vf_list,vmap2. rewrite Znth_vgen by assumption.
   rewrite (BO j Hj Act). apply acc_rvv_step;[assumption|apply CV;assumption|apply CO;assumption].
Qed.

Theorem bias_active_vec : forall vl n k col A W V,
 0<=vl<=Zlength V -> active_valid vl V ->
 (forall j,0<=j<vl ->col+j<n ->
  Znth j V 0=NeonLib.bits32(Znth (bias_index k (col+j)) W (NeonLib.of32 0))) ->
 rvv_acc_vec vl n k 0 col A W V.
Proof.
 intros vl n k col A W V HL HV HB. split;[assumption|]. split;[assumption|].
 intros j Hj Act. rewrite HB,acc_zero by assumption. left;reflexivity.
Qed.

Set Printing All.
Print Assumptions active_app_prefix.
Print Assumptions fma_prefix_length.
Print Assumptions fma_active_vec.
Print Assumptions bias_active_vec.

Definition rvv_result_vec (vl n k col:Z) (A W:list fp32) (V:list Z) (lo hi:fp32) :=
 0<=vl<=Zlength V /\ active_valid vl V /\
 forall j,0<=j<vl ->col+j<n ->
 observed_bits (Znth j V 0) (result k (col+j) A W lo hi).

Lemma fixed_clamp_observed : forall v a lo hi,
 0<=v<4294967296 ->0<=a<4294967296 ->
 0<=lo<4294967296 ->0<=hi<4294967296 ->observed_bits v a ->
 observed_bits (fixed_clamp v lo hi) (fixed_clamp a lo hi).
Proof.
 intros v a lo hi HV HA HL HH O.
 eapply observed_trans with (b:=NeonLib.nl_fmax (NeonLib.nl_fmin v hi) lo).
 - apply fixed_clamp_range;assumption.
 - apply neon_max_range;[apply neon_min_range;assumption|assumption].
 - apply fixed_clamp_range;assumption.
 - apply observed_sym. apply clamp_acc_observed;try assumption. left;reflexivity.
 - apply clamp_acc_observed;assumption.
Qed.

(* Scalar fixed_clamp is the already checked two-merge repair expression.
   Connecting all QCP vector calls to this pointwise model remains separate. *)
Definition rvv_clamped_list vl (V:list Z) (lo hi:fp32) :=
 vgen vl (fun j=>fixed_clamp (Znth j V 0) (NeonLib.bits32 lo) (NeonLib.bits32 hi)).

Theorem clamp_active_vec : forall vl n k col A W V lo hi T,
 rvv_acc_vec vl n k k col A W V ->
 rvv_result_vec vl n k col A W (rvv_clamped_list vl V lo hi++T) lo hi.
Proof.
 intros vl n k col A W V lo hi T [HL [HV HO]].
 assert(HLen:Zlength(rvv_clamped_list vl V lo hi)=vl).
 { unfold rvv_clamped_list. apply Zlength_vgen;lia. }
 split;[rewrite Zlength_app,HLen;pose proof(Zlength_nonneg T);lia|].
 split.
 - intros j Hj. rewrite (active_app_prefix vl _ T ltac:(lia) HLen j Hj).
   unfold rvv_clamped_list. rewrite Znth_vgen by assumption.
   apply fixed_clamp_range;[apply HV;assumption|apply NeonLib.bits32_range|apply NeonLib.bits32_range].
 - intros j Hj Act. rewrite (active_app_prefix vl _ T ltac:(lia) HLen j Hj).
   unfold rvv_clamped_list,result. rewrite Znth_vgen by assumption.
   apply fixed_clamp_observed;[apply HV;assumption|apply acc_range|apply NeonLib.bits32_range|apply NeonLib.bits32_range|apply HO;assumption].
Qed.

Theorem store_active_window : forall vl n k col A W V lo hi,
 col+vl<=n ->rvv_result_vec vl n k col A W V lo hi ->
 window_good k col vl A W (rv_vse_f32_list vl V) lo hi.
Proof.
 intros vl n k col A W V lo hi Bound [HL [HV HO]]. split.
 - unfold rv_vse_f32_list. apply Zlength_vgen;lia.
 - intros j Hj. unfold ibits,rv_vse_f32_list. rewrite Znth_vgen by assumption.
   change (observed_bits (NeonLib.bits32(NeonLib.of32(Znth j V 0))) (result k (col+j) A W lo hi)).
   rewrite NeonLib.bits32_of32 by (apply HV;assumption). apply HO;lia.
Qed.

Print Assumptions fixed_clamp_observed.
Print Assumptions clamp_active_vec.
Print Assumptions store_active_window.
