From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_4.
Proof. unfold test_rvv_entail_wit_4;right;intros.
 assert(HP:0<=env_pixels E-output_pixels<env_pixels E)by lia.
 assert(HR:0<=0<env_rows E)by lia.
 destruct(pool_valid_row E (env_pixels E-output_pixels)0 PreH3 HP HR)as[HA[HI[HE HS]]].
 assert(Haddr:i_first=row_at E (env_pixels E-output_pixels)0+4*c_offset)by lia.
 rewrite Z.sub_diag. change(0 ÷4)with 0.
 rewrite(sublist_self (row_window E (env_pixels E-output_pixels)0 c_offset vl)vl ltac:(symmetry;apply row_window_length;lia)).
 pose proof(loaded_window_row_match E (env_pixels E-output_pixels)0 c_offset vl T ltac:(lia))as HM.
 rewrite Haddr.
 sep_apply(env_window_restore E (env_pixels E-output_pixels)0 c_offset vl PreH3 HP HR ltac:(lia) ltac:(lia) ltac:(lia)).
 opaque_arrays. entailer_with ltac:(assumption).
Qed.
