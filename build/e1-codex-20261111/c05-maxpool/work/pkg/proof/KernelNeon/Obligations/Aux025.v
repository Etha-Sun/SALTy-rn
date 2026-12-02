From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_25 : test_neon_partial_solve_wit_25.
Proof. unfold test_neon_partial_solve_wit_25;try left;k_intro;
 change sizeof(CHAR)with(1:Z)in *;change sizeof(PTR)with(8:Z)in *;
 subst;rewrite ?Z.mul_1_r,?Z.mul_0_l,?Z.add_0_r,?Z.sub_diag,?Z.quot_0_l by lia;
 entailer_with ltac:(first[assumption|lia]);try lia.
 all: unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;csimpl;entailer_with ltac:(first[assumption|lia]).
 all:try apply UIntArray.full_to_undef_full. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_25.
