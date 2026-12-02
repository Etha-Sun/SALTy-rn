(* Entry flattening/step/pair proof structure reused from old FloatIndirect/MatrixModel.
   Arithmetic recurrence is the new unified RVV/NEON observation model, not its old
   intrinsic contracts. Repeated entries and arbitrary zero-buffer contents remain. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib.
From C03Bridge Require Import DomainAudit.
From C03Gemm Require Import GemmModel.
From FloatIndirect Require Import InputMapping.
Local Open Scope Z_scope.
Lemma flat_input_bits : forall K zero offset entries refs blocks j k,
 0<K ->input_mapping K zero offset entries refs blocks ->
 0<=j<Zlength refs ->0<=k<K ->
 ibits (flat_inputs blocks refs K) (j*K+k)=ibits (input_window blocks refs K j) k.
Proof.
 intros. unfold ibits,input_window.
 change (bits32(Znth (j*K+k) (flat_inputs blocks refs K) fp32_zero)=
 bits32(Znth k (reference_values blocks (reference_at refs j) K) fp32_zero)).
 rewrite (flat_inputs_entry_float K zero offset entries refs blocks j k) by assumption.
 reflexivity.
Qed.
Theorem ig_entry_step : forall K zero offset entries refs blocks j k col W,
 0<K ->input_mapping K zero offset entries refs blocks ->
 0<=j<Zlength refs ->0<=k<K ->
 acc (j*K+k+1) (total_depth K refs) col (flat_inputs blocks refs K) W=
 rv_ffma (ibits (input_window blocks refs K j) k)
 (wbits W (total_depth K refs) col (j*K+k))
 (acc (j*K+k) (total_depth K refs) col (flat_inputs blocks refs K) W).
Proof. intros;rewrite acc_succ by nia;rewrite (flat_input_bits K zero offset entries refs blocks j k) by assumption;reflexivity. Qed.
Theorem ig_entry_pair : forall K zero offset entries refs blocks j k col W,
 0<K ->input_mapping K zero offset entries refs blocks ->
 0<=j<Zlength refs ->0<=k ->k+1<K ->
 acc (j*K+k+2) (total_depth K refs) col (flat_inputs blocks refs K) W=
 rv_ffma (ibits (input_window blocks refs K j) (k+1))
 (wbits W (total_depth K refs) col (j*K+k+1))
 (rv_ffma (ibits (input_window blocks refs K j) k)
 (wbits W (total_depth K refs) col (j*K+k))
 (acc (j*K+k) (total_depth K refs) col (flat_inputs blocks refs K) W)).
Proof.
 intros;replace (j*K+k+2) with (j*K+(k+1)+1) by ring.
 rewrite (ig_entry_step K zero offset entries refs blocks j (k+1)) by (assumption||lia).
 replace (j*K+(k+1)) with (j*K+k+1) by ring.
 rewrite (ig_entry_step K zero offset entries refs blocks j k) by (assumption||lia).
 reflexivity.
Qed.
Lemma ig_entry_end : forall j K D col A W,
 acc (j*K+K) D col A W=acc ((j+1)*K) D col A W.
Proof. intros;f_equal;ring. Qed.
Theorem ig_entry_neon_observed : forall K zero offset entries refs blocks j k col W v,
 0<K ->input_mapping K zero offset entries refs blocks ->
 0<=j<Zlength refs ->0<=k<K ->0<=v<4294967296 ->
 observed_bits v (acc (j*K+k) (total_depth K refs) col (flat_inputs blocks refs K) W) ->
 observed_bits (nl_fma v (ibits (input_window blocks refs K j) k)
 (wbits W (total_depth K refs) col (j*K+k)))
 (acc (j*K+k+1) (total_depth K refs) col (flat_inputs blocks refs K) W).
Proof.
 intros. rewrite <- (flat_input_bits K zero offset entries refs blocks j k) by assumption.
 apply acc_neon_step;assumption||nia.
Qed.
Theorem ig_entry_rvv_observed : forall K zero offset entries refs blocks j k col W v,
 0<K ->input_mapping K zero offset entries refs blocks ->
 0<=j<Zlength refs ->0<=k<K ->0<=v<4294967296 ->
 observed_bits v (acc (j*K+k) (total_depth K refs) col (flat_inputs blocks refs K) W) ->
 observed_bits (rv_ffma (ibits (input_window blocks refs K j) k)
 (wbits W (total_depth K refs) col (j*K+k)) v)
 (acc (j*K+k+1) (total_depth K refs) col (flat_inputs blocks refs K) W).
Proof.
 intros. rewrite <- (flat_input_bits K zero offset entries refs blocks j k) by assumption.
 apply acc_rvv_step;assumption||nia.
Qed.
Set Printing All.
Print Assumptions flat_input_bits.
Print Assumptions ig_entry_step.
Print Assumptions ig_entry_pair.
Print Assumptions ig_entry_end.
Print Assumptions ig_entry_neon_observed.
Print Assumptions ig_entry_rvv_observed.
