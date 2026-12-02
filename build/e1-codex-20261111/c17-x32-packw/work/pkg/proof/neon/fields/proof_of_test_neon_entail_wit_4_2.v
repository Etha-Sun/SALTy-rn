From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From AUXLib Require Import int_auto.
From C17Phase Require Import PhaseFacts.
From C17Inner Require Import InnerGeometry.
From C17Word Require Import WordFacts.
From C17Initial Require Import InitialFacts.
Ltac c17_open_initial :=
 repeat match goal with H:context[c17_initial_params] |- _ =>
 unfold c17_initial_params in H;
 destruct H as [? [? [? [? [? [? [? [? [? ?]]]]]]]]]
 end;
 try unfold c17_initial_params.
Ltac c17_resource_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;poly_store_unfold;Rename pre_process_pure.
Ltac c17_arithmetic_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;c17_open_initial;poly_store_unfold;Rename pre_process_pure.
Lemma proof_of_test_neon_entail_wit_4_2 : test_neon_entail_wit_4_2.
Proof. unfold test_neon_entail_wit_4_2. right. intros. c17_open_initial. entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_neon_entail_wit_4_2.
