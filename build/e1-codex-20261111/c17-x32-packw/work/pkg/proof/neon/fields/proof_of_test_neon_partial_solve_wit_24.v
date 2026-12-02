From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From C17Initial Require Import InitialFacts.
Ltac c17_open_initial :=
 unfold c17_initial_params in *;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
Ltac c17_resource_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;poly_store_unfold;Rename pre_process_pure.
Ltac c17_arithmetic_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;c17_open_initial;poly_store_unfold;Rename pre_process_pure;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
Lemma proof_of_test_neon_partial_solve_wit_24 : test_neon_partial_solve_wit_24.
Proof. c17_resource_pre.
 repeat match goal with |- context[c17_pair_progress ?F ?G ?O ?g ?t ?d] =>
  let S:=fresh "State" in remember(c17_pair_progress F G O g t d)as S end.
 repeat match goal with |- context[n_vld2_lane_u32 ?W ?X ?k] =>
  let V:=fresh "Vector" in remember(n_vld2_lane_u32 W X k)as V end.
 lazymatch goal with |- _ |-- ?Q => lazymatch Q with context[UIntArray.undef_full ?p 4] =>
 match goal with |- context[UIntArray.full p 4 ?L] => pose proof(UIntArray.full_to_undef_full p 4 L)as Hforget end end end.
 sep_apply Hforget. entailer!. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_24.
