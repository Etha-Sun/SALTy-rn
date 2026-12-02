From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonLoop FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_21.
Proof. unfold test_neon_entail_wit_21;right;intros.
 subst pooling_elements channels. rewrite !Z.sub_diag.
 destruct(a_initial_loop_at E(env_pixels E-output_pixels)PreH2 ltac:(lia))as[HO HI]. rewrite HO,HI.
 destruct(pool_valid_table E(env_pixels E-output_pixels)PreH2 ltac:(lia))as[HT HX].
 unfold a_prev_ptr,a_counter_ok;rewrite Z.eqb_refl. rewrite !Z.add_0_r,<-HT.
 entailer_with ltac:(lia||assumption). right;unfold a_rep;rewrite Z.sub_diag;reflexivity.
Qed.
