From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_5.
Proof. unfold test_rvv_entail_wit_5;right;intros.
 assert(HP:0<=env_pixels E-output_pixels<env_pixels E)by lia.
 assert(HR:0<=1<env_rows E)by lia.
 pose proof(initialized_registers E (env_pixels E-output_pixels)c_offset vl V_2 T PreH29)as HM.
 pose proof(env_table_read E (env_pixels E-output_pixels)1 PreH4 HP HR)as HT.
 subst id. sep_apply HT.
 opaque_arrays. entailer_with ltac:(assumption).
Qed.
