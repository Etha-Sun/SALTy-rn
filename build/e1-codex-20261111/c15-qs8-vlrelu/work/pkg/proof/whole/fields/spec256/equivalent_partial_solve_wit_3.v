From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrSpec256 Require Import unit_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof. unfold equivalent_partial_solve_wit_3. intro Hcall; clear Hcall. unfold equivalent_partial_solve_wit_3_aux. intros. char_width. rewrite values_length by lia. entailer!. Qed.
Print Assumptions proof_of_equivalent_partial_solve_wit_3.
