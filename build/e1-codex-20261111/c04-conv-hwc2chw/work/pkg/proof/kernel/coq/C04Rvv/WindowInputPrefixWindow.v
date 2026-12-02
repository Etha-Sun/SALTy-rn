(* Nonempty pure numerical/layout domains for the sealed original-C witness. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From C04Rvv Require Import ReadPresence WitnessAddresses.
Import ListNotations.
Local Open Scope Z_scope.
Lemma finite_window : forall F p count,
 0<p ->Forall(fun i=>present F(p+4*Z.of_nat i))(seq 0 count) ->window F p(Z.of_nat count).
Proof.
 intros F p count HP HW;split;[exact HP|];split;[lia|].
 intros i HI;rewrite Forall_forall in HW.
 replace i with(Z.of_nat(Z.to_nat i))by(rewrite Z2Nat.id by lia;reflexivity).
 apply HW;apply in_seq;lia.
Qed.
Ltac check_window count :=
 match goal with |-window witness_memory ?p _ =>
 change(window witness_memory p(Z.of_nat count));apply(finite_window witness_memory p count) end;
 [cbv[witness_input witness_zero witness_weights witness_params];lia
 |repeat first[apply Forall_cons|apply Forall_nil|solve[apply witness_address_present;vm_compute;repeat first[left;reflexivity|right]]]].
Lemma witness_input_prefix_window : window witness_memory(witness_input-12)81.
Proof. check_window 81%nat. Qed.
Print Assumptions witness_input_prefix_window.
