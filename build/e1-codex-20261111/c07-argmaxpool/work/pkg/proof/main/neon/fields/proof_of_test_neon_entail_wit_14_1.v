From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonSeed NeonLookup FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_14_1.
Proof. unfold test_neon_entail_wit_14_1;right;intros.
 assert(Hbase:0<pooling_elements-k).
 { assert(Hb:pooling_elements-k<>0).
 { apply a_prev_ptr_nonzero with(p:=output_at E(env_pixels E-output_pixels)+4*(channels-c));congruence. } lia. }
 pose proof(a_previous_registers E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c)4 R R_2 ltac:(assumption)ltac:(lia)Hbase ltac:(lia)ltac:(lia)ltac:(lia)ltac:(assumption)ltac:(assumption))as HR.
 unfold a_prev_ptr. assert(Hb:(pooling_elements-k =? 0)=false)by(apply Z.eqb_neq;lia);rewrite Hb.
 change(sizeof(FLOAT))with 4;change(sizeof(UINT))with 4.
 entailer_with ltac:(lia||assumption).
 apply a_seed_continue;try lia;assumption.
Qed.
