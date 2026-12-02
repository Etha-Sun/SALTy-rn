(* Nonempty pure numerical/layout domains for the sealed original-C witness. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From C04Rvv Require Import ReadPresence WitnessAddresses.
Import ListNotations.
Local Open Scope Z_scope.
From C04Rvv Require Import WindowInputWindow.
From C04Rvv Require Import WindowZeroWindow.
From C04Rvv Require Import WindowWeightsWindow.
From C04Rvv Require Import WindowParamsWindow.
From C04Rvv Require Import WindowInputPrefixWindow.
From C04Rvv Require Import WindowZeroPrefixWindow.
Theorem witness_input_domain :
 input_domain witness_memory witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4.
Proof.
 unfold input_domain.
 refine(conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj witness_input_window (conj witness_zero_window (conj witness_weights_window witness_params_window))))))))))))).
 all: cbv[footprint witness_input witness_zero witness_weights witness_params];vm_compute;intuition congruence.
Qed.
Theorem witness_B_prefix_domain : b_prefix_domain witness_memory witness_input witness_zero 5 5.
Proof.
 unfold b_prefix_domain.
 refine(conj _ (conj _ (conj witness_input_prefix_window witness_zero_prefix_window))).
 all: cbv[footprint witness_input witness_zero];vm_compute;intuition congruence.
Qed.
Definition witness_owned :=map(fun i=>witness_output+4*Z.of_nat i)(seq 0 36).
Lemma witness_owned_nodup : NoDup witness_owned.
Proof.
 unfold witness_owned;apply NoDup_map_NoDup_ForallPairs.
 - intros x y HX HY HE;apply Nat2Z.inj;lia.
 - apply seq_NoDup.
Qed.
Theorem witness_output_owned : output_owned witness_owned witness_output 12 36 4 0 3 3.
Proof.
 split;[exact witness_owned_nodup|].
 intros c y x HC HY HX;unfold witness_owned;apply in_map_iff.
 exists(Z.to_nat(9*c+3*y+x));split.
 - rewrite Z2Nat.id by lia;ring.
 - apply in_seq;lia.
Qed.
Theorem witness_output_layout : output_layout witness_output 12 36 5 5 4 3.
Proof. unfold output_layout,witness_output;vm_compute;intuition congruence. Qed.
Print Assumptions witness_input_domain.
Print Assumptions witness_B_prefix_domain.
Print Assumptions witness_output_owned.
Print Assumptions witness_output_layout.
