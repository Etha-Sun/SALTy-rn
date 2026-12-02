From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts OutputFacts PrefixFacts.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_which_implies_wit_16.
Proof. unfold test_rvv_which_implies_wit_16;right;intros.
 subst output. change(sizeof(FLOAT))with 4.
 replace(c_offset*4)with(4*c_offset)by lia.
 pose proof(output_prefix_extend E (env_pixels E-output_pixels)c_offset vl V_2 I_2 PreH1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH8)as HP.
 rewrite <-HP. apply env_output_store;assumption||lia.
Qed.
