From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import ObservationFacts.
From C17Observe Require Import observe_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma observe_strategy1_correctness : observe_strategy1.
Proof. pre_process_default.
 match goal with Hnd:NoDup ?W, Hin:In ?p ?W, Hx:pw_exact ?O ?p ?x |- _ =>
 pose proof(proj1(pw_output_exact_loan W O p x Hnd Hin Hx))as Hr end.
 sep_apply Hr. entailer!.
Qed.
Lemma observe_strategy2_correctness : observe_strategy2.
Proof. pre_process_default.
 match goal with Hnd:NoDup ?W, Hin:In ?p ?W, Hx:pw_exact ?O ?p ?x |- _ =>
 pose proof(proj2(pw_output_exact_loan W O p x Hnd Hin Hx))as Hr end.
 sep_apply Hr. entailer!.
Qed.
Module CheckedObserve : observe_Strategy_Correct.
Definition observe_strategy1_correctness := observe_strategy1_correctness.
Definition observe_strategy2_correctness := observe_strategy2_correctness.
End CheckedObserve.
Print Assumptions observe_strategy1_correctness.
Print Assumptions observe_strategy2_correctness.
