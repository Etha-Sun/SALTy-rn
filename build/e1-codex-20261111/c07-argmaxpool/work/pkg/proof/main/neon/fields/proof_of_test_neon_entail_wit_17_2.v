From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonSeed FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_17_2.
Proof. unfold test_neon_entail_wit_17_2;right;intros.
 assert(Hbase:pooling_elements-k=0).
 { eapply a_prev_ptr_zero with(p:=output_at E(env_pixels E-output_pixels)+4*(channels-c)).
 - pose proof(output_cursor_positive E(env_pixels E-output_pixels)(channels-c)ltac:(assumption) ltac:(lia)ltac:(lia));lia.
 - congruence. }
 rewrite Hbase in *. unfold a_prev_ptr;try rewrite Z.eqb_refl.
 entailer_with ltac:(lia||assumption).
 apply a_seed_first;try lia;assumption.
Qed.
