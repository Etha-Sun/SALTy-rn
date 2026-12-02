From KernelRvv Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_22 : test_rvv_partial_solve_wit_22.
Proof. unfold test_rvv_partial_solve_wit_22;intro Hpure;unfold test_rvv_partial_solve_wit_22_aux;try left;k_intro.
 change sizeof(CHAR) with (1:Z) in *.
 change sizeof(PTR) with (8:Z) in *.
 subst.
 rewrite ?Z.mul_1_r,?Z.mul_0_l,?Z.add_0_r,?Z.sub_diag.
 entailer_with ltac:(first[assumption|lia]);try lia.
 all: unfold Types.UndefStructPredvfloat32m8_t;csimpl;exact(derivable1_refl _). Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_22.
