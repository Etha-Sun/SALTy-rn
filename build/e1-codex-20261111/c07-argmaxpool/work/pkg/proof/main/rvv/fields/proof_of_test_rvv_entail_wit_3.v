From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts RvvStructs128 FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_3.
Proof. unfold test_rvv_entail_wit_3;left;intros.
 assert(HP:0<=env_pixels E-output_pixels<env_pixels E)by lia.
 assert(HR:0<=0<env_rows E)by lia.
 assert(HB:c_offset+vl<=env_channels E)by lia.
 destruct(pool_valid_row E (env_pixels E-output_pixels)0 PreH2 HP HR)as[HA[HI[HE HS]]].
 pose proof(env_table_restore E (env_pixels E-output_pixels)0 PreH2 HP HR)as HT.
 rewrite Z.add_0_r in HT.
 opaque_subst. normalize_row_cursors.
 sep_apply HT.
 pose proof(env_window_read E (env_pixels E-output_pixels)0 c_offset vl PreH2 HP HR ltac:(lia) ltac:(lia) HB)as HF.
 sep_apply HF.
 unfold UndefStructPredvfloat32m8_t. csimpl.
 change(sizeof(PTR))with 8.
 sep_apply store_ptr_undef_store_ptr.
 opaque_arrays. entailer_with ltac:(lia||assumption).
Qed.
