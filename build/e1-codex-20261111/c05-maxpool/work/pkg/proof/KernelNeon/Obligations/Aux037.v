From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_37 : test_neon_partial_solve_wit_37.
Proof. unfold test_neon_partial_solve_wit_37;try left;k_intro;entailer_with ltac:(first[assumption|lia]);try lia.
 all: unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;csimpl;entailer_with ltac:(first[assumption|lia]). Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_37.
