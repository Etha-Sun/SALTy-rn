From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonMemory FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_which_implies_wit_29.
Proof. unfold test_neon_which_implies_wit_29;right;intros.
 destruct(pool_valid_output E(env_pixels E-output_pixels)PreH1 ltac:(lia))as[HH1[HH2[HH3[HA[HI HE]]]]].
 subst i. sep_apply(a_index_overwrite E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c+a_tail2 c)1 PreH1 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 sep_apply(uint_undef_as_bytes(index_at E(env_pixels E-output_pixels)+4*(channels-c+a_tail2 c))). opaque_arrays;entailer_with ltac:(lia||assumption).
Qed.
