From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv512 Require Import kernel_goal.
Lemma proof_of_test_rvv_partial_solve_wit_45_pure : test_rvv_partial_solve_wit_45_pure.
Proof. LLM_pre_process ltac:(lia).
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *.
 repeat match goal with |-context[(?p+?d)-?p]=>replace((p+d)-p)with d by ring end.
 rewrite ?Z.sub_diag.
 try rewrite !Z.quot_mul by lia.
 try rewrite !Z.rem_mul by lia.
 try replace(0÷4)with 0 by reflexivity.
 try replace(8÷4)with 2 by reflexivity.
 try rewrite !Z.rem_0_l by lia.
 try solve[entailer_with ltac:(lia)|lia|reflexivity]. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_45_pure.
