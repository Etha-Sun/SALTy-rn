From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Require Import KernelFacts.
Local Opaque rd_mem IntArray.full UIntArray.full e1_prefix e1_inputs e1_zero.
Lemma proof_of_test_rvv_entail_wit_1 : test_rvv_entail_wit_1.
Proof. unfold test_rvv_entail_wit_1; left; intros. unfold e1_C005 in *. rewrite Z.sub_diag, e1_prefix_zero. rewrite sublist_self by lia. rewrite ?IntArray.full_empty. entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_1.
