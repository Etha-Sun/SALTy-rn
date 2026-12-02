From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonLoop FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_22.
Proof. unfold test_neon_entail_wit_22;right;intros.
 assert(Hk:k=0)by lia;subst k.
 unfold a_loop_output,a_loop_index;rewrite Z.eqb_refl.
 replace(env_pixels E-(output_pixels-1))with(env_pixels E-output_pixels+1)by lia.
 destruct(prefix_finished E(env_pixels E-output_pixels)ltac:(lia))as[HO HI];rewrite HO,HI.
 subst. rewrite !unsigned_unsigned_add_l by lia.
 repeat match goal with|-context[unsigned_last_nbits ?x 64]=>change(unsigned_last_nbits x 64)with(u64 x)end.
 rewrite table_native_step,offset_native_step,output_native_step,index_native_step.
 entailer_with ltac:(lia||assumption).
Qed.
