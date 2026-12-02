(* C-017b on the flattened logical IGEMM recurrence, and XNNPACK +0 padding. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From FloatIndirect Require Import InputMapping.
From C03Bridge Require Import DomainAudit ClampObsBridge RvvAccBridge.
From C03Gemm Require Import GemmModel.
From C03Conditions Require Import Conditions ZeroSkip.
Require Import IgemmModel.
Local Open Scope Z_scope.

Definition zero_entries (K zero:Z) (entries:list Z)
  (refs:list input_reference) (blocks:list input_block) : Prop :=
  forall j,0<=j<Zlength refs -> Znth j entries 0=zero ->
  forall d,0<=d<K -> ibits (input_window blocks refs K j) d=0.

Definition igemm_nan_free (n K zero:Z) (entries:list Z)
  (refs:list input_reference) (blocks:list input_block) (W:list fp32) (lo hi:fp32) :=
  zero_entries K zero entries refs blocks /\
  row_nan_free n (total_depth K refs) (flat_inputs blocks refs K) W lo hi.

Theorem zero_entry_step_observed : forall n K zero off entries refs blocks W lo hi j d col,
  0<K -> input_mapping K zero off entries refs blocks ->
  0<=j<Zlength refs -> 0<=d<K -> 0<=col<n -> Znth j entries 0=zero ->
  igemm_nan_free n K zero entries refs blocks W lo hi ->
  observed_bits
    (acc (j*K+d+1) (total_depth K refs) col (flat_inputs blocks refs K) W)
    (acc (j*K+d) (total_depth K refs) col (flat_inputs blocks refs K) W).
Proof.
  intros n K zero off entries refs blocks W lo hi j d col HK Mapping Hj Hd Hcol E [Zero Domain].
  rewrite (ig_entry_step K zero off entries refs blocks j d col W) by assumption.
  rewrite (Zero j Hj E d Hd).
  destruct Domain as [_ [_ [_ [NW Prefix]]]].
  assert (Ht:0<=j*K+d<total_depth K refs) by (unfold total_depth;nia).
  apply zero_fma_bits_observed.
  - apply wbits_range.
  - apply acc_range.
  - apply NW;assumption.
  - apply Prefix;[assumption|lia].
  - rewrite <- (Zero j Hj E d Hd).
    rewrite <- (ig_entry_step K zero off entries refs blocks j d col W) by assumption.
    apply Prefix;[assumption|lia].
Qed.

Theorem zero_entry_prefix_observed : forall (steps:nat) n K zero off entries refs blocks W lo hi j col,
  0<K -> input_mapping K zero off entries refs blocks ->
  0<=j<Zlength refs -> Z.of_nat steps<=K -> 0<=col<n -> Znth j entries 0=zero ->
  igemm_nan_free n K zero entries refs blocks W lo hi ->
  observed_bits
    (acc (j*K+Z.of_nat steps) (total_depth K refs) col (flat_inputs blocks refs K) W)
    (acc (j*K) (total_depth K refs) col (flat_inputs blocks refs K) W).
Proof.
  induction steps as [|steps IH];intros n K zero off entries refs blocks W lo hi j col HK Mapping Hj Bound Hcol E Domain.
  - replace (j*K+Z.of_nat 0) with (j*K) by (cbn;lia). left;reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (j*K+Z.succ(Z.of_nat steps)) with (j*K+Z.of_nat steps+1) by lia.
    eapply observed_trans with
      (b:=acc (j*K+Z.of_nat steps) (total_depth K refs) col (flat_inputs blocks refs K) W).
    + apply acc_range.
    + apply acc_range.
    + apply acc_range.
    + eapply (zero_entry_step_observed n K zero off entries refs blocks W lo hi j (Z.of_nat steps) col);
        try eassumption;rewrite Nat2Z.inj_succ in Bound;lia.
    + eapply (IH n K zero off entries refs blocks W lo hi j col);
        try eassumption;rewrite Nat2Z.inj_succ in Bound;lia.
Qed.

Theorem zero_entry_skip_observed : forall n K zero off entries refs blocks W lo hi j col,
  0<K -> input_mapping K zero off entries refs blocks ->
  0<=j<Zlength refs -> 0<=col<n -> Znth j entries 0=zero ->
  igemm_nan_free n K zero entries refs blocks W lo hi ->
  observed_bits
    (acc ((j+1)*K) (total_depth K refs) col (flat_inputs blocks refs K) W)
    (acc (j*K) (total_depth K refs) col (flat_inputs blocks refs K) W).
Proof.
  intros. replace ((j+1)*K) with (j*K+Z.of_nat(Z.to_nat K)) by (rewrite Z2Nat.id by lia;ring).
  eapply (zero_entry_prefix_observed (Z.to_nat K) n K zero off entries refs blocks W lo hi j col);
    try eassumption. rewrite Z2Nat.id by lia. lia.
Qed.

Set Printing All.
Print Assumptions zero_entry_step_observed.
Print Assumptions zero_entry_prefix_observed.
Print Assumptions zero_entry_skip_observed.
