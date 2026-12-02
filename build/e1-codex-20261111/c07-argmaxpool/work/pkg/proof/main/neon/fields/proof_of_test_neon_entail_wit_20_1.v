From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonLoop FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_20_1.
Proof. unfold test_neon_entail_wit_20_1;right;intros.
 subst pooling_elements channels.
 destruct(a_pass_next E(env_pixels E-output_pixels)k PreH2 ltac:(lia)ltac:(lia))as[HO HI];rewrite HO,HI.
 rewrite a_rep_add_one. unfold a_min in *. unfold a_prev_ptr,a_counter_ok.
 rewrite Z.min_r in * by lia.
 assert(Hbase:(env_rows E-(k-9) =? 0)=false)by(apply Z.eqb_neq;lia);rewrite Hbase.
 entailer_with ltac:(lia||assumption). right;f_equal;lia.
Qed.
