From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib.
From C03Gemm Require Import GemmModel.
From C03Conditions Require Import Conditions.
Require Import RvvVector RvvOriginalVector.
Local Open Scope Z_scope.
Definition original_clamp_vv_calls cap vl V lo hi (TM TX:list Z) :=
 rv_vfmax_vv_list vl
  (rv_vfmin_vv_list vl V (rv_vfmv_v_f_list cap (bits32 hi))++TM)
  (rv_vfmv_v_f_list cap (bits32 lo))++TX.
Lemma original_clamp_vv_length : forall cap vl V lo hi TM TX,
 0<=vl ->Zlength(original_clamp_vv_calls cap vl V lo hi TM TX)=vl+Zlength TX.
Proof.
 intros. unfold original_clamp_vv_calls,rv_vfmax_vv_list,vmap2.
 rewrite Zlength_app,Zlength_vgen by assumption. reflexivity.
Qed.
Lemma original_clamp_vv_lane : forall cap vl V lo hi TM TX j,
 0<=vl<=cap ->0<=j<vl ->
 Znth j(original_clamp_vv_calls cap vl V lo hi TM TX)0=
 original_clamp (Znth j V 0)(bits32 lo)(bits32 hi).
Proof.
 intros cap vl V lo hi TM TX j HV Hj.
 unfold original_clamp_vv_calls,rv_vfmax_vv_list,rv_vfmin_vv_list,vmap2.
 rewrite active_app_prefix with(vl:=vl)by(try apply Zlength_vgen;lia).
 rewrite Znth_vgen by assumption.
 rewrite active_app_prefix with(vl:=vl)by(try apply Zlength_vgen;lia).
 rewrite Znth_vgen by assumption.
 unfold rv_vfmv_v_f_list. repeat rewrite Znth_vgen by lia. reflexivity.
Qed.
Theorem original_clamp_vv_result : forall cap vl n k col A W V lo hi TM TX,
 0<=vl<=cap ->0<=k ->0<=col ->col+vl<=n ->row_nan_free n k A W lo hi ->
 rvv_acc_vec vl n k k col A W V ->
 rvv_result_vec vl n k col A W(original_clamp_vv_calls cap vl V lo hi TM TX)lo hi.
Proof.
 intros cap vl n k col A W V lo hi TM TX HC HK Hcol Hn HD HV.
 pose proof(original_clamp_calls_result vl n k col A W V lo hi TM TX HK Hcol Hn HD HV)as[HL[HB HO]].
 split.
 - rewrite original_clamp_vv_length by lia. rewrite original_clamp_calls_length in HL by lia. exact HL.
 - split.
   + intros j Hj. rewrite original_clamp_vv_lane by assumption.
     rewrite <-original_clamp_calls_lane with(vl:=vl)(TM:=TM)(TX:=TX)by assumption.
     apply HB;assumption.
   + intros j Hj Act. rewrite original_clamp_vv_lane by assumption.
     rewrite <-original_clamp_calls_lane with(vl:=vl)(TM:=TM)(TX:=TX)by assumption.
     apply HO;assumption.
Qed.
Print Assumptions original_clamp_vv_result.
