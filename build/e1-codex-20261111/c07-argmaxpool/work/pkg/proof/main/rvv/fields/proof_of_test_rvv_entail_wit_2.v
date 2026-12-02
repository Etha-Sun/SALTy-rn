From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_2.
Proof. unfold test_rvv_entail_wit_2;right;intros.
 assert(HP:0<=env_pixels E-output_pixels<env_pixels E)by lia.
 destruct(pool_valid_table E (env_pixels E-output_pixels) PreH8 HP)as[HA[HI HE]].
 pose proof(env_table_read E (env_pixels E-output_pixels)0 PreH8 HP ltac:(lia))as HR.
 rewrite Z.add_0_r in HR. rewrite <-HA in HR.
 subst input. sep_apply HR.
 change(sizeof(FLOAT))with 4. rewrite unsigned_unsigned_add_r by lia.
 change(unsigned_last_nbits(input_offset+c_offset*4)64)with(u64(input_offset+c_offset*4)).
 opaque_arrays. entailer_with ltac:(lia||assumption).
Qed.
