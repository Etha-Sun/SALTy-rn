From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_49 : test_neon_partial_solve_wit_49.
Proof. unfold test_neon_partial_solve_wit_49;intro Hpure;unfold test_neon_partial_solve_wit_49_aux;try left;k_intro;
 assert(Hcases:first_c=0\/first_c=1\/first_c=2\/first_c=3)by lia;
 destruct Hcases as[Hc|[Hc|[Hc|Hc]]];subst first_c;
 repeat match goal with H:Z.land _ _ <>0 |- _=>progress cbv in H end;
 try contradiction;change sizeof(CHAR) with(1:Z) in *;change sizeof(PTR) with(8:Z) in *;
 subst;rewrite ?Z.mul_1_r,?Z.mul_0_l,?Z.add_0_r,?Z.sub_diag;
 entailer_with ltac:(first[assumption|lia]);try lia.
 all: unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;csimpl;entailer_with ltac:(first[assumption|lia]). Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_49.
