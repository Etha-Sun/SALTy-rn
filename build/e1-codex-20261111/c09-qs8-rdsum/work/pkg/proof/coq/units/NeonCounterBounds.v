From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_safety_wit_44 : test_neon_safety_wit_44.
Proof.
 unfold test_neon_safety_wit_44;intros.
 assert(Pos : 0 < current_batch) by assumption.
 assert(Upper : current_batch <= 252).
 { match goal with H : current_batch <= e1_min252 ?rr |- _ =>
     pose proof(Z.le_min_r rr 252) as Limit;
     unfold e1_min252 in H;lia end. }
 assert(B : -2147483648 <= current_batch - 7 <= 2147483647) by lia.
 entailer_with ltac:(first[exact(proj1 B)|exact(proj2 B)]).
Qed.
Print Assumptions proof_of_test_neon_safety_wit_44.
Lemma proof_of_test_neon_safety_wit_107 : test_neon_safety_wit_107.
Proof.
 unfold test_neon_safety_wit_107;intros.
 assert(Pos : 0 < current_batch) by assumption.
 assert(Upper : current_batch <= 252).
 { match goal with H : current_batch <= e1_min252 ?rr |- _ =>
     pose proof(Z.le_min_r rr 252) as Limit;
     unfold e1_min252 in H;lia end. }
 assert(B : -2147483648 <= current_batch - 7 <= 2147483647) by lia.
 entailer_with ltac:(first[exact(proj1 B)|exact(proj2 B)]).
Qed.
Print Assumptions proof_of_test_neon_safety_wit_107.
