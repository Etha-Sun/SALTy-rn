(* Original vfmin/vfmax calls, with independent arbitrary tails at both calls. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From C03Bridge Require Import DomainAudit RepairBridge ClampObsBridge.
From C03Gemm Require Import GemmModel.
From C03Conditions Require Import Conditions.
Require Import RvvVector.
Local Open Scope Z_scope.

Definition original_clamp_calls vl V lo hi (TM TX:list Z) :=
  rv_vfmax_vf_list vl
    (rv_vfmin_vf_list vl V (bits32 hi) ++ TM) (bits32 lo) ++ TX.

Lemma original_clamp_calls_length : forall vl V lo hi TM TX,
  0<=vl -> Zlength (original_clamp_calls vl V lo hi TM TX)=vl+Zlength TX.
Proof.
  intros. unfold original_clamp_calls,rv_vfmax_vf_list,vmap1.
  rewrite Zlength_app, Zlength_vgen by assumption. reflexivity.
Qed.

Lemma original_clamp_calls_lane : forall vl V lo hi TM TX j,
  0<=j<vl -> Znth j (original_clamp_calls vl V lo hi TM TX) 0=
    original_clamp (Znth j V 0) (bits32 lo) (bits32 hi).
Proof.
  intros vl V lo hi TM TX j Hj.
  unfold original_clamp_calls,original_clamp,rv_vfmax_vf_list,rv_vfmin_vf_list,vmap1.
  rewrite active_app_prefix with (vl:=vl) by (try apply Zlength_vgen;lia).
  rewrite Znth_vgen by assumption.
  rewrite active_app_prefix with (vl:=vl) by (try apply Zlength_vgen;lia).
  rewrite Znth_vgen by assumption. reflexivity.
Qed.

Theorem original_clamp_calls_result : forall vl n k col A W V lo hi TM TX,
  0<=k -> 0<=col -> col+vl<=n -> row_nan_free n k A W lo hi ->
  rvv_acc_vec vl n k k col A W V ->
  rvv_result_vec vl n k col A W (original_clamp_calls vl V lo hi TM TX) lo hi.
Proof.
  intros vl n k col A W V lo hi TM TX Hk Hcol Hbound Domain [HL [HV HO]].
  split.
  - rewrite original_clamp_calls_length by lia. pose proof (Zlength_nonneg TX). lia.
  - split.
    + intros j Hj. rewrite original_clamp_calls_lane by assumption.
      destruct Domain as [Nl [Nh [_ [_ Prefix]]]].
      pose proof (Prefix (col+j) k ltac:(lia) ltac:(lia)) as Na.
      pose proof (HO j Hj ltac:(lia)) as O.
      pose proof (observed_non_nan (Znth j V 0) (acc k k (col+j) A W)
        (HV j Hj) (acc_range k k (col+j) A W) O Na) as Nv.
      rewrite <- reference_clamp_original by
        (try assumption; try apply NeonLib.bits32_range; try (apply HV;assumption)).
      apply fixed_clamp_range;
        [apply HV;assumption|apply NeonLib.bits32_range|apply NeonLib.bits32_range].
    + intros j Hj Act. rewrite original_clamp_calls_lane by assumption.
      eapply (original_result_matches_reference n k (col+j) A W lo hi (Znth j V 0));
        [exact Hk|lia|exact Domain|apply HV;exact Hj|apply HO;assumption].
Qed.

Set Printing All.
Print Assumptions original_clamp_calls_length.
Print Assumptions original_clamp_calls_lane.
Print Assumptions original_clamp_calls_result.
