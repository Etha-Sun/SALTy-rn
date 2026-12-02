From KernelNeon Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts PassFacts KernelFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_87_8 : test_neon_entail_wit_87_8.
Proof.
 unfold test_neon_entail_wit_87_8;right;k_intro;rename g_2 into gold.
 change sizeof(FLOAT)with(4:Z)in *.
 assert(HcCases:c=0\/c=1\/c=2\/c=3)by lia.
 destruct HcCases as[Hc|[Hc|[Hc|Hc]]];subst c;
 repeat match goal with H:Z.land _ _ =0 |- _=>progress cbv in H end;try contradiction;lia.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_87_8.
