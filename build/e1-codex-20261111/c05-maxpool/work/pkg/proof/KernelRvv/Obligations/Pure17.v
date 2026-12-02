From KernelRvv Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_17_pure : test_rvv_partial_solve_wit_17_pure.
Proof. unfold test_rvv_partial_solve_wit_17_pure;left;k_intro.
 change sizeof(CHAR) with (1:Z) in *.
 change sizeof(PTR) with (8:Z) in *.
 subst.
 unfold derivable1,andp,coq_prop;intros;repeat split;
 repeat match goal with
 | |- context[Z.rem ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 | |- context[Z.modulo ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 | |- context[Z.quot ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 | |- context[Z.div ?x 4]=>let E:=fresh in assert(E:x=0)by lia;rewrite E
 end;cbn;lia. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_17_pure.
