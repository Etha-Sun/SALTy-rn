From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_99_pure : test_neon_partial_solve_wit_99_pure.
Proof. unfold test_neon_partial_solve_wit_99_pure;try left;k_intro;
 assert(Hcases:c=0\/c=1\/c=2\/c=3)by lia;
 destruct Hcases as[Hc|[Hc|[Hc|Hc]]];subst c;
 repeat match goal with H:Z.land _ _ <>0 |- _=>progress cbv in H end;
 try contradiction;k_pure. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_99_pure.
