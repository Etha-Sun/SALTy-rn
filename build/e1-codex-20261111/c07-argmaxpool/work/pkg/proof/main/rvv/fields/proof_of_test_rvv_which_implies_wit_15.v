From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts OutputFacts.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_which_implies_wit_15.
Proof. unfold test_rvv_which_implies_wit_15;right;intros.
 subst output. change(sizeof(FLOAT))with 4.
 replace(c_offset*4)with(4*c_offset)by lia.
 destruct(pool_valid_output E (env_pixels E-output_pixels) PreH1 ltac:(lia))as[HA[HI[HE[HB[HJ HF]]]]].
 eapply derivable1_trans;[exact(env_output_overwrite E (env_pixels E-output_pixels) c_offset vl PreH1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))|].
 entailer!;lia.
Qed.
