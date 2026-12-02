From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
Lemma proof_of_test_rvv_partial_solve_wit_63_pure : test_rvv_partial_solve_wit_63_pure.
Proof.
 unfold test_rvv_partial_solve_wit_63_pure;left;intros.
 replace(output-output)with 0 in * by lia.
 cbn [Z.quot Z.div Z.modulo].
 pre_process;entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_63_pure.
Lemma proof_of_test_rvv_return_wit_1 : test_rvv_return_wit_1.
Proof.
 unfold test_rvv_return_wit_1;right;intros.
 assert(channels=0)by lia;subst channels.
 rewrite Z.sub_0_r,e1_prefix_final.
 entailer!.
Qed.
Print Assumptions proof_of_test_rvv_return_wit_1.
