From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts OutputFacts PrefixFacts.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_which_implies_wit_18.
Proof. unfold test_rvv_which_implies_wit_18;right;intros.
 subst index. change(sizeof(UINT))with 4.
 replace(c_offset*4)with(4*c_offset)by lia.
 pose proof(index_prefix_extend E (env_pixels E-output_pixels)c_offset vl V_2 I_2 PreH1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH8)as HP.
 rewrite <-HP. apply env_index_store;assumption||lia.
Qed.
