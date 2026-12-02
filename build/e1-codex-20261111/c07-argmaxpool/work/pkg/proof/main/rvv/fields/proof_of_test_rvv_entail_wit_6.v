From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_6.
Proof. unfold test_rvv_entail_wit_6;right;intros.
 assert(HP:0<=env_pixels E-output_pixels<env_pixels E)by lia.
 assert(HR:0<=1<env_rows E)by lia.
 pose proof(env_table_restore E (env_pixels E-output_pixels)1 PreH2 HP HR)as HT.
 replace(pooling_elements-(pooling_elements-1))with 1 by lia.
 opaque_subst. normalize_row_cursors. sep_apply HT.
 change(sizeof(PTR))with 8. change(pool_u32 1)with 1.
 opaque_arrays. entailer_with ltac:(lia||assumption).
Qed.
