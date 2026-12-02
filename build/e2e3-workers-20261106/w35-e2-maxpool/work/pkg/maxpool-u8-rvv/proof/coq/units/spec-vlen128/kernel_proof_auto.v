Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From MpEq128 Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import Mp.MpModel Mp.MpModel2.
Require Import VektoRvv.RvvModel.
Require Import Spec.Observation.
Local Open Scope sac.

From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpObs MpTac MpTac2 MpTac3.
From Spec Require Import Observation.

Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof. unfold equivalent_safety_wit_1. intros; pre_process; try (entailer!); try (repeat split; lia); try cancel.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof. unfold equivalent_partial_solve_wit_1_pure. intros; pre_process; try (entailer!); try (repeat split; lia); try cancel.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof. unfold equivalent_partial_solve_wit_1, equivalent_partial_solve_wit_1_aux. intros _. intros; pre_process; try (entailer!); try (repeat split; lia); try cancel.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof. unfold equivalent_partial_solve_wit_2_pure. intros; pre_process; try (entailer!); try (repeat split; lia); try cancel.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof. unfold equivalent_partial_solve_wit_2, equivalent_partial_solve_wit_2_aux. intros _. intros; pre_process; try (entailer!); try (repeat split; lia); try cancel.
Qed.

