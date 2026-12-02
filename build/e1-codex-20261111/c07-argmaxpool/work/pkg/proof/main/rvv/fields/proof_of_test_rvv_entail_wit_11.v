From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import InitFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_11.
Proof. unfold test_rvv_entail_wit_11;left;intros.
 assert(HP:0<=env_pixels E-output_pixels)by lia.
 assert(Hdone:c_offset=env_channels E)by lia.
 rewrite Hdone.
 replace(env_pixels E-(output_pixels-1))with(env_pixels E-output_pixels+1)by lia.
 destruct(prefix_finished E (env_pixels E-output_pixels)HP)as[HO HI].
 rewrite HO,HI. opaque_subst.
 rewrite !unsigned_unsigned_add_l by lia.
 repeat match goal with |-context[unsigned_last_nbits ?x 64]=>change(unsigned_last_nbits x 64)with(u64 x)end.
 rewrite table_native_step,offset_native_step,output_native_step,index_native_step.
 opaque_arrays. entailer_with ltac:(lia||assumption).
Qed.
