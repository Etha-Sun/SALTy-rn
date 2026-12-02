(* [VEKTO-C-017b]: explicit sequential FMA prefixes of active logical outputs.
   This condition allows safe infinities, and includes d=0 (the bias).
   This is a mathematical support model, not a C-body correctness proof. *)
From Coq Require Import ZArith List Bool Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import DomainAudit RepairBridge ClampBridge
  FmaBridge RvvAccBridge ClampObsBridge.
From C03Gemm Require Import GemmModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition row_nan_free (n k:Z) (A W:list fp32) (lo hi:fp32) : Prop :=
  isnan32 (bits32 lo)=false /\ isnan32 (bits32 hi)=false /\
  (forall d, 0<=d<k -> isnan32 (ibits A d)=false) /\
  (forall col d, 0<=col<n -> 0<=d<k -> isnan32 (wbits W k col d)=false) /\
  (forall col d, 0<=col<n -> 0<=d<=k -> isnan32 (acc d k col A W)=false).

Definition problem_nan_free (mr n k:Z) (A:list (list fp32))
  (W:list fp32) (lo hi:fp32) : Prop :=
  forall r, 0<=r<mr -> row_nan_free n k (Znth r A nil) W lo hi.

Definition original_clamp a lo hi := rv_fmax (rv_fmin a hi) lo.

Lemma original_min_choice : forall a b,
  isnan32 a=false -> isnan32 b=false ->
  rv_fmin a b=a \/ rv_fmin a b=b.
Proof.
  intros a b Na Nb. unfold rv_fmin. rewrite Na,Nb.
  destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|];
    try destruct (sign32 a); auto.
Qed.

Lemma original_min_non_nan : forall a b,
  isnan32 a=false -> isnan32 b=false -> isnan32 (rv_fmin a b)=false.
Proof.
  intros a b Na Nb. destruct (original_min_choice a b Na Nb) as [E|E];
    rewrite E; assumption.
Qed.

Lemma original_min_range : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  isnan32 a=false -> isnan32 b=false -> 0<=rv_fmin a b<4294967296.
Proof.
  intros a b Ha Hb Na Nb. destruct (original_min_choice a b Na Nb); lia.
Qed.

(* The old reference clamp is only a pure mathematical definition. No repair
   patch or repaired C code is included or invoked by this package. *)
Lemma reference_min_original : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  isnan32 a=false -> isnan32 b=false -> fixed_min a b=rv_fmin a b.
Proof.
  intros a b Ha Hb Na Nb. unfold fixed_min.
  rewrite repaired_lane_cases by assumption. now rewrite Na,Nb.
Qed.

Lemma reference_max_original : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  isnan32 a=false -> isnan32 b=false -> fixed_max a b=rv_fmax a b.
Proof.
  intros a b Ha Hb Na Nb. unfold fixed_max.
  rewrite repaired_lane_cases by assumption. now rewrite Na,Nb.
Qed.

Theorem reference_clamp_original : forall a lo hi,
  0<=a<4294967296 -> 0<=lo<4294967296 -> 0<=hi<4294967296 ->
  isnan32 a=false -> isnan32 lo=false -> isnan32 hi=false ->
  fixed_clamp a lo hi=original_clamp a lo hi.
Proof.
  intros a lo hi Ha Hl Hh Na Nl Nh. unfold fixed_clamp,original_clamp.
  rewrite reference_min_original by assumption.
  apply reference_max_original; try assumption.
  - now apply original_min_range.
  - now apply original_min_non_nan.
Qed.

Lemma observed_non_nan : forall v a,
  0<=v<4294967296 -> 0<=a<4294967296 ->
  observed_bits v a -> isnan32 a=false -> isnan32 v=false.
Proof.
  intros v a Hv Ha [E|[Z|N]] Na.
  - now rewrite E.
  - apply andb_true_iff in Z. destruct Z as [Zv Za].
    rewrite <- nan_views by lia. now apply zero_not_nan.
  - apply andb_true_iff in N. destruct N as [Nv Na'].
    rewrite nan_views in Na' by lia. congruence.
Qed.

Theorem original_clamp_acc_observed : forall v a lo hi,
  0<=v<4294967296 -> 0<=a<4294967296 ->
  0<=lo<4294967296 -> 0<=hi<4294967296 ->
  observed_bits v a -> isnan32 a=false -> isnan32 lo=false -> isnan32 hi=false ->
  observed_bits (original_clamp v lo hi) (fixed_clamp a lo hi).
Proof.
  intros v a lo hi Hv Ha Hl Hh O Na Nl Nh.
  assert (Nv:isnan32 v=false) by (exact (observed_non_nan v a Hv Ha O Na)).
  rewrite <- reference_clamp_original by assumption.
  eapply observed_trans with (b:=NeonLib.nl_fmax (NeonLib.nl_fmin v hi) lo).
  - apply fixed_clamp_range; assumption.
  - apply neon_max_range; [now apply neon_min_range|assumption].
  - apply fixed_clamp_range; assumption.
  - apply observed_sym. apply clamp_acc_observed; try assumption. left; reflexivity.
  - now apply clamp_acc_observed.
Qed.

Theorem original_result_matches_reference : forall n k col A W lo hi v,
  0<=k -> 0<=col<n -> row_nan_free n k A W lo hi ->
  0<=v<4294967296 -> observed_bits v (acc k k col A W) ->
  observed_bits (original_clamp v (bits32 lo) (bits32 hi))
                (result k col A W lo hi).
Proof.
  intros n k col A W lo hi v Hk Hcol [Nl [Nh [_ [_ Prefix]]]] Hv O.
  unfold result. apply original_clamp_acc_observed; try assumption;
    [apply acc_range|apply NeonLib.bits32_range|apply NeonLib.bits32_range|apply Prefix;lia].
Qed.

Example rejects_zero_times_infinity :
  ~ row_nan_free 1 1 [of32 0]
      [of32 0;of32 0;of32 0;of32 0;of32 0;of32 0;of32 0;of32 0;of32 2139095040]
      (of32 3212836864) (of32 1065353216).
Proof.
  intros [_ [_ [_ [_ Prefix]]]]. specialize (Prefix 0 1 ltac:(lia) ltac:(lia)).
  vm_compute in Prefix. discriminate.
Qed.

Example permits_safe_infinite_bias :
  row_nan_free 1 1 [of32 0]
      [of32 2139095040;of32 0;of32 0;of32 0;of32 0;of32 0;of32 0;of32 0;of32 1065353216]
      (of32 3212836864) (of32 1065353216).
Proof.
  repeat split; try reflexivity.
  - intros d Hd. assert(d=0) by lia. subst d. vm_compute; reflexivity.
  - intros col d Hcol Hd. assert(col=0 /\ d=0) as [-> ->] by lia. vm_compute; reflexivity.
  - intros col d Hcol Hd. assert(col=0) by lia. subst col.
    assert(d=0 \/ d=1) as [E|E] by lia; rewrite E; vm_compute; reflexivity.
Qed.

Set Printing All.
Print Assumptions original_min_choice.
Print Assumptions original_min_non_nan.
Print Assumptions original_min_range.
Print Assumptions reference_min_original.
Print Assumptions reference_max_original.
Print Assumptions reference_clamp_original.
Print Assumptions observed_non_nan.
Print Assumptions original_clamp_acc_observed.
Print Assumptions original_result_matches_reference.
Print Assumptions rejects_zero_times_infinity.
Print Assumptions permits_safe_infinite_bias.
