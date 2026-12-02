From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof. unfold test_neon_entail_wit_1. right. intros. repeat rewrite Z.sub_diag;repeat rewrite qlr_values_zero. replace (0-PM) with (-PM) by lia. replace (0-NM) with (-NM) by lia. entailer!. Qed.
Print Assumptions proof_of_test_neon_entail_wit_1.
