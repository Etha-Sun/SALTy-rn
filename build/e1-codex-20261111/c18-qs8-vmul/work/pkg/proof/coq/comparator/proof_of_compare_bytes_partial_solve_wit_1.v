From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Comparator Require Import flat_goal.
From Qs8Model Require Import ComparatorModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From Qs8Model Require Import ComparatorArray.
Lemma proof_of_compare_bytes_partial_solve_wit_1 : compare_bytes_partial_solve_wit_1.
Proof. unfold compare_bytes_partial_solve_wit_1. intros;subst;rewrite ?sizeof_char in *;entailer!;try lia;apply qs8_comparator_borrow;lia. Qed.
Print Assumptions proof_of_compare_bytes_partial_solve_wit_1.
