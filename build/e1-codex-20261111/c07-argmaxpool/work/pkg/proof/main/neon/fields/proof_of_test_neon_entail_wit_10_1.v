From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonRows FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_10_1.
Proof. unfold test_neon_entail_wit_10_1;right;intros. rewrite(a_row_real E(pooling_elements-k)8 ltac:(lia)). unfold a_min;repeat rewrite Z.min_r by lia. entailer_with ltac:(lia||assumption);try(f_equal;lia). Qed.
