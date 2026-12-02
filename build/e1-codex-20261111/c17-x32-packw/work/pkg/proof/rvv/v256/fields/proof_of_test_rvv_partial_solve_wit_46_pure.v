From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv256 Require Import kernel_goal StructLayout.
Lemma proof_of_test_rvv_partial_solve_wit_46_pure:test_rvv_partial_solve_wit_46_pure.
Proof. LLM_pre_process ltac:(lia).
 all: cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *.
 all: rewrite ?sizeof_uint in *.
 all: repeat match goal with |-context[(?p+?d)-?p]=>replace((p+d)-p)with d by ring end.
 all: rewrite ?Z.sub_diag.
 all: try rewrite !Z.quot_mul by lia.
 all: try rewrite !Z.rem_mul by lia.
 all: try replace(0÷4)with 0 by reflexivity.
 all: try replace(8÷4)with 2 by reflexivity.
 all: try rewrite !Z.rem_0_l by lia.
 all: try solve[entailer_with ltac:(lia)|lia|reflexivity|apply rv_sparse_disjoint_stride8].
 all: try entailer_with ltac:(lia).
 all: try apply rv_sparse_disjoint_stride8. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_46_pure.
