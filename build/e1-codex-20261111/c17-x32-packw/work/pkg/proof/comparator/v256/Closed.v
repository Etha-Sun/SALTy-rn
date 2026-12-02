From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import ObservationFacts.
From C17Packw Require Import packw_strategy_proof.
From C17Observe Require Import observe_strategy_proof.
From C17Spec Require Import spec_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_pw_read_output_return_wit_1 : pw_read_output_return_wit_1.
Proof. pre_process_default. Qed.
Print Assumptions proof_of_pw_read_output_return_wit_1.

Lemma proof_of_pw_read_output_partial_solve_wit_1 : pw_read_output_partial_solve_wit_1.
Proof. pre_process_default.
 all: match goal with Hnd:NoDup ?W, Hin:In ?p ?W, Hx:pw_exact ?O ?p ?x |- _ => pose proof(proj1(pw_output_exact_loan W O p x Hnd Hin Hx))as Hr end.
 all: sep_apply Hr; entailer!. Qed.
Print Assumptions proof_of_pw_read_output_partial_solve_wit_1.

Lemma proof_of_test_equivalence_safety_wit_1 : test_equivalence_safety_wit_1.
Proof. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_safety_wit_1.

Lemma proof_of_test_equivalence_return_wit_1 : test_equivalence_return_wit_1.
Proof. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_return_wit_1.

Lemma proof_of_test_equivalence_partial_solve_wit_1_pure : test_equivalence_partial_solve_wit_1_pure.
Proof. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_1_pure.

Lemma proof_of_test_equivalence_partial_solve_wit_1 : test_equivalence_partial_solve_wit_1.
Proof. unfold test_equivalence_partial_solve_wit_1; intros _. unfold test_equivalence_partial_solve_wit_1_aux. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_1.

Lemma proof_of_test_equivalence_partial_solve_wit_2_pure : test_equivalence_partial_solve_wit_2_pure.
Proof. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_2_pure.

Lemma proof_of_test_equivalence_partial_solve_wit_2 : test_equivalence_partial_solve_wit_2.
Proof. unfold test_equivalence_partial_solve_wit_2; intros _. unfold test_equivalence_partial_solve_wit_2_aux. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_2.

Lemma proof_of_test_equivalence_partial_solve_wit_3_pure : test_equivalence_partial_solve_wit_3_pure.
Proof. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_3_pure.

Lemma proof_of_test_equivalence_partial_solve_wit_3 : test_equivalence_partial_solve_wit_3.
Proof. unfold test_equivalence_partial_solve_wit_3; intros _. unfold test_equivalence_partial_solve_wit_3_aux. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_3.

Lemma proof_of_test_equivalence_partial_solve_wit_4_pure : test_equivalence_partial_solve_wit_4_pure.
Proof. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_4_pure.

Lemma proof_of_test_equivalence_partial_solve_wit_4 : test_equivalence_partial_solve_wit_4.
Proof. unfold test_equivalence_partial_solve_wit_4; intros _. unfold test_equivalence_partial_solve_wit_4_aux. pre_process_default.
 all: try match goal with Hv:pw_program_storage ?F ?W ?G |- _ => pose proof(proj1(proj2 Hv))as Hnodup end.
 all: unfold pw_exact,pw_observation in *.
 all: rewrite ?pw_program_idempotent in *; entailer!. Qed.
Print Assumptions proof_of_test_equivalence_partial_solve_wit_4.

Module CheckedSpec : VC_Correct.
Include CheckedStrategies.
Include CheckedObserve.
Definition proof_of_pw_read_output_return_wit_1 := proof_of_pw_read_output_return_wit_1.
Definition proof_of_pw_read_output_partial_solve_wit_1 := proof_of_pw_read_output_partial_solve_wit_1.
Definition proof_of_test_equivalence_safety_wit_1 := proof_of_test_equivalence_safety_wit_1.
Definition proof_of_test_equivalence_return_wit_1 := proof_of_test_equivalence_return_wit_1.
Definition proof_of_test_equivalence_partial_solve_wit_1_pure := proof_of_test_equivalence_partial_solve_wit_1_pure.
Definition proof_of_test_equivalence_partial_solve_wit_1 := proof_of_test_equivalence_partial_solve_wit_1.
Definition proof_of_test_equivalence_partial_solve_wit_2_pure := proof_of_test_equivalence_partial_solve_wit_2_pure.
Definition proof_of_test_equivalence_partial_solve_wit_2 := proof_of_test_equivalence_partial_solve_wit_2.
Definition proof_of_test_equivalence_partial_solve_wit_3_pure := proof_of_test_equivalence_partial_solve_wit_3_pure.
Definition proof_of_test_equivalence_partial_solve_wit_3 := proof_of_test_equivalence_partial_solve_wit_3.
Definition proof_of_test_equivalence_partial_solve_wit_4_pure := proof_of_test_equivalence_partial_solve_wit_4_pure.
Definition proof_of_test_equivalence_partial_solve_wit_4 := proof_of_test_equivalence_partial_solve_wit_4.
End CheckedSpec.
