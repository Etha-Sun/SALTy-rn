From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonRows FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_12.
Proof. unfold test_neon_entail_wit_12;right;intros.
 rewrite !Z.sub_diag,!Z.mul_0_r,!Z.add_0_r.
 entailer_with ltac:(lia||assumption).
Qed.
