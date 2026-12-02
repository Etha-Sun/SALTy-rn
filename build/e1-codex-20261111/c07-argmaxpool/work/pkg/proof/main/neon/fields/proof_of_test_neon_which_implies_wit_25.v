From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonMemory FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_which_implies_wit_25.
Proof. unfold test_neon_which_implies_wit_25;right;intros.
 destruct(pool_valid_output E(env_pixels E-output_pixels)PreH1 ltac:(lia))as[HH1[HH2[HH3[HA[HI HE]]]]].
 subst i. sep_apply(a_index_overwrite E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c)2 PreH1 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 opaque_arrays;entailer_with ltac:(lia||assumption).
Qed.
