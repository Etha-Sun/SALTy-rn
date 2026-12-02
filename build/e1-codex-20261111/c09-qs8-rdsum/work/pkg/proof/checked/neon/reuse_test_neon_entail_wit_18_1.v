From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_18_1 : test_neon_entail_wit_18_1.
Proof. unfold test_neon_entail_wit_18_1;right;intros.
assert(Pos:0<current_batch)by lia.
repeat match goal with H:e1_inner_gate ?rr current_batch ?p ?q |- _=>
 let E:=fresh in pose proof H as E;unfold e1_inner_gate in E;
 destruct E as[[Hrr Hdead]|E];[lia|];clear H end.
unfold e1_selected.
entailer_with ltac:(intuition lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_18_1.
