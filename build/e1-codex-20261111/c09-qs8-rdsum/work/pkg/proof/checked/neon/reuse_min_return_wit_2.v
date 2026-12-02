From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_min_return_wit_2 : min_return_wit_2.
Proof. unfold min_return_wit_2;intros;rewrite <-derivable1_orp_intros1;entailer!. Qed.
Print Assumptions proof_of_min_return_wit_2.
