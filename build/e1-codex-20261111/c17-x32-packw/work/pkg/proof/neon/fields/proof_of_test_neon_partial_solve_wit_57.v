From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From C17Struct Require Import StructBridge.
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
Lemma proof_of_test_neon_partial_solve_wit_57 : test_neon_partial_solve_wit_57.
Proof. c17_resource_pre.
 unfold c17_bias_window in *.
 match goal with |- context[pw_data_rest ?F ?p] =>
  assert(Hp:pw_present F p)by (match goal with Hw:pw_window F p ?n |- _ => exact(c17_input_member F p n Hw ltac:(lia)) end);
  match goal with Hnd:pw_map_nodup F |- _ => pose proof(proj1(pw_data_pop F p Hnd Hp))as Hr end end.
 sep_apply Hr. entailer!. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_57.
