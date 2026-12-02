From KernelRvv Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_17 : test_rvv_partial_solve_wit_17.
Proof. unfold test_rvv_partial_solve_wit_17;intro Hpure;unfold test_rvv_partial_solve_wit_17_aux;try left;k_intro.
 change sizeof(CHAR) with (1:Z) in *.
 change sizeof(PTR) with (8:Z) in *.
 subst.
 rewrite ?Z.mul_1_r,?Z.mul_0_l,?Z.add_0_r,?Z.sub_diag.
 repeat match goal with
 | |- context[Z.rem ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 | |- context[Z.modulo ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 | |- context[Z.quot ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 | |- context[Z.div ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 end.
 rewrite ?Z.quot_0_l,?Z.rem_0_l by discriminate.
 entailer_with ltac:(first[assumption|lia]);try lia.
 all: match goal with |- ?G=>idtac G end. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_17.
