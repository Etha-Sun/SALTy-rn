From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Require Import KernelFacts.
Local Opaque rd_mem IntArray.full UIntArray.full e1_prefix e1_inputs e1_zero.
Lemma proof_of_test_rvv_entail_wit_3_2 : test_rvv_entail_wit_3_2.
Proof. unfold test_rvv_entail_wit_3_2;left;intros. rexists T_2. rexists TW. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. replace (240-240) with 0 in * by lia. rewrite e1_v16_zero. unfold e1_min240; rewrite Z.min_r by lia. rewrite !logic_equiv_andp_assoc. repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]). sepcon_assoc_change;cancel. Qed.
Print Assumptions proof_of_test_rvv_entail_wit_3_2.
