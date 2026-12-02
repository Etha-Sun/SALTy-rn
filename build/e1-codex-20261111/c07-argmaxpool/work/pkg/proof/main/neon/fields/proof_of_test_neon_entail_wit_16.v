From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonVCSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_16.
Proof. unfold test_neon_entail_wit_16;right;intros. change(sizeof(FLOAT))with 4.
 entailer_with ltac:(lia||assumption).
 all: eapply mixed_input_row_match;try eassumption;try(apply a_row_valid);lia.
Qed.
