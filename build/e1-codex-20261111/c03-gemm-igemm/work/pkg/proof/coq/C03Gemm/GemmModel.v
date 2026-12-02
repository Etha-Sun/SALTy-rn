(* Shared scalar recurrence for the exact NR8 packed layout; K/N are arbitrary
   nonnegative integers. Padding entries are never observed for active columns. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import DomainAudit RepairBridge ClampBridge FmaBridge RvvAccBridge ClampObsBridge.
Import ListNotations.
Local Open Scope Z_scope.
Definition panel_count (n:Z) := (n+7)/8.
Definition bias_index (k col:Z) := 8*(k+1)*(col/8)+col mod 8.
Definition weight_index (k col d:Z) := bias_index k col+8*(d+1).
Definition ibits (A:list fp32) (d:Z) := bits32 (Znth d A (of32 0)).
Definition wbits (W:list fp32) (k col d:Z) := bits32 (Znth (weight_index k col d) W (of32 0)).
Fixpoint acc_nat (d:nat) (k col:Z) (A W:list fp32) : Z :=
  match d with
  | O => bits32 (Znth (bias_index k col) W (of32 0))
  | S j => rv_ffma (ibits A (Z.of_nat j)) (wbits W k col (Z.of_nat j)) (acc_nat j k col A W)
  end.
Definition acc (d k col:Z) (A W:list fp32) := acc_nat (Z.to_nat d) k col A W.
Definition result (k col:Z) (A W:list fp32) (lo hi:fp32) :=
  fixed_clamp (acc k k col A W) (bits32 lo) (bits32 hi).
Definition row_ok (n k:Z) (A W Y:list fp32) (lo hi:fp32) : Prop :=
  Zlength Y=n /\ forall col, 0<=col<n -> observed_bits (ibits Y col) (result k col A W lo hi).
Definition rows_ok (mr n k:Z) (A:list (list fp32)) (W:list fp32)
  (Y:list (list fp32)) (lo hi:fp32) : Prop :=
  Zlength Y=mr /\ forall r, 0<=r<mr -> row_ok n k (Znth r A []) W (Znth r Y []) lo hi.
Lemma ibits_range : forall A d, 0<=ibits A d<4294967296.
Proof. intros. unfold ibits. apply NeonLib.bits32_range. Qed.
Lemma wbits_range : forall W k col d, 0<=wbits W k col d<4294967296.
Proof. intros. unfold wbits. apply NeonLib.bits32_range. Qed.
Lemma acc_range : forall d k col A W, 0<=acc d k col A W<4294967296.
Proof.
  intros. unfold acc. destruct (Z.to_nat d); cbn [acc_nat];
    unfold rv_ffma; apply NeonLib.bits32_range.
Qed.
Lemma acc_zero : forall k col A W,
  acc 0 k col A W=bits32 (Znth (bias_index k col) W (of32 0)).
Proof. reflexivity. Qed.
Lemma acc_succ : forall d k col A W, 0<=d ->
  acc (d+1) k col A W=rv_ffma (ibits A d) (wbits W k col d) (acc d k col A W).
Proof.
  intros. unfold acc. replace (d+1) with (Z.succ d) by lia.
  rewrite Z2Nat.inj_succ by lia.
  change (rv_ffma (ibits A (Z.of_nat (Z.to_nat d))) (wbits W k col (Z.of_nat (Z.to_nat d))) (acc_nat (Z.to_nat d) k col A W) = rv_ffma (ibits A d) (wbits W k col d) (acc_nat (Z.to_nat d) k col A W)).
  rewrite Z2Nat.id by assumption. reflexivity.
Qed.
Lemma result_range : forall k col A W lo hi, 0<=result k col A W lo hi<4294967296.
Proof.
  intros. unfold result. apply fixed_clamp_range; [apply acc_range|apply NeonLib.bits32_range|apply NeonLib.bits32_range].
Qed.
Theorem acc_neon_step : forall d k col A W v,
  0<=d -> 0<=v<4294967296 -> observed_bits v (acc d k col A W) ->
  observed_bits (NeonLib.nl_fma v (ibits A d) (wbits W k col d)) (acc (d+1) k col A W).
Proof.
  intros. rewrite acc_succ by assumption. apply neon_acc_step; try assumption;
    [apply acc_range|apply ibits_range|apply wbits_range].
Qed.
Theorem acc_rvv_step : forall d k col A W v,
  0<=d -> 0<=v<4294967296 -> observed_bits v (acc d k col A W) ->
  observed_bits (rv_ffma (ibits A d) (wbits W k col d) v) (acc (d+1) k col A W).
Proof.
  intros. rewrite acc_succ by assumption. apply rvv_acc_observed; try assumption;
    [apply acc_range|apply ibits_range|apply wbits_range].
Qed.
Theorem result_neon_clamp : forall k col A W lo hi v,
  0<=v<4294967296 -> observed_bits v (acc k k col A W) ->
  observed_bits (NeonLib.nl_fmax (NeonLib.nl_fmin v (bits32 hi)) (bits32 lo)) (result k col A W lo hi).
Proof.
  intros. unfold result. apply clamp_acc_observed; try assumption;
    [apply acc_range|apply NeonLib.bits32_range|apply NeonLib.bits32_range].
Qed.
Theorem vfma_rel_one_lane : forall X B C R j v x y,
  0<=j<4 -> n_vfmaq_f32_rel X B C R ->
  0<=lane j X<4294967296 -> 0<=v<4294967296 ->
  0<=x<4294967296 -> 0<=y<4294967296 ->
  observed_bits (lane j X) v -> lane j B=x -> lane j C=y ->
  0<=lane j R<4294967296 /\ observed_bits (lane j R) (rv_ffma x y v).
Proof.
  intros X B C R j v x y Hj Rel HX Hv Hx Hy O BX CY.
  apply n_vfmaq_f32_rel_iff in Rel. destruct Rel as [_ Rel].
  specialize (Rel j Hj). rewrite BX,CY in Rel.
  destruct Rel as [E|E]; rewrite E; split; try (apply neon_fma_range; assumption).
  - now apply neon_acc_step.
  - rewrite rvv_fma_comm. now apply neon_acc_step.
Qed.
Set Printing All.
Print Assumptions acc_range.
Print Assumptions acc_succ.
Print Assumptions result_range.
Print Assumptions acc_neon_step.
Print Assumptions acc_rvv_step.
Print Assumptions result_neon_clamp.
Print Assumptions vfma_rel_one_lane.
