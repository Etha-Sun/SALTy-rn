From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonRows FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_10_2.
Proof. unfold test_neon_entail_wit_10_2;right;intros. rewrite(a_row_pad E(pooling_elements-k)8 ltac:(lia)). rewrite a_row_zero in * by lia. unfold a_min in *;repeat rewrite Z.min_l in * by lia;rewrite ?Z.add_0_r in *. entailer_with ltac:(lia||assumption);try(f_equal;lia). Qed.
