From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrSpec128 Require Import unit_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_compare_outputs_partial_solve_wit_1 : compare_outputs_partial_solve_wit_1.
Proof. unfold compare_outputs_partial_solve_wit_1. intros. char_width. fsep_apply(CharArray.full_split_to_missing_i a_pre i n_pre X 0 ltac:(lia)). entailer!; char_width; apply derivable1_refl. Qed.
Print Assumptions proof_of_compare_outputs_partial_solve_wit_1.
