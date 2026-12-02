(* The differing written coordinate is independent of the initial output map. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From C04Rvv Require Import ComparatorPoint.
Local Open Scope Z_scope.
Definition witness_A_from O :=named_A witness_memory O witness_input witness_zero witness_weights witness_output 5 5 1 4 12 36 0 3 lo25 hi25.
Definition witness_B_from O :=named_B witness_memory O witness_input witness_zero witness_weights witness_output 5 5 1 4 12 36 0 3 lo25 hi25.
Lemma witness_A_cell_any : forall O,witness_A_from O(witness_output+16)=Some(fp32_of_bits 0).
Proof. intros;vm_compute;reflexivity. Qed.
Lemma witness_B_cell_any : forall O,witness_B_from O(witness_output+16)=Some(fp32_of_bits 1065353216).
Proof. intros;vm_compute;reflexivity. Qed.
Lemma witness_A_observed_cell : forall O OA,
 state_related OA(witness_A_from O) ->exists a,OA(witness_output+16)=Some a /\fp_related a(fp32_of_bits 0).
Proof.
 intros O OA HA;specialize(HA(witness_output+16));unfold state_related in HA.
 rewrite witness_A_cell_any in HA;destruct(OA(witness_output+16))as[a|]eqn:HE;[exists a;auto|contradiction].
Qed.
Theorem all_initial_maps_distinguished : forall O OA,
 state_related OA(witness_A_from O) ->~state_related OA(witness_B_from O).
Proof.
 intros O OA HA HB;destruct(witness_A_observed_cell O OA HA)as[a[HE Hzero]].
 specialize(HB(witness_output+16));unfold state_related in HB;rewrite HE,witness_B_cell_any in HB.
 eapply zero_related_excludes_one;eassumption.
Qed.
Print Assumptions witness_A_cell_any.
Print Assumptions witness_B_cell_any.
Print Assumptions witness_A_observed_cell.
Print Assumptions all_initial_maps_distinguished.
