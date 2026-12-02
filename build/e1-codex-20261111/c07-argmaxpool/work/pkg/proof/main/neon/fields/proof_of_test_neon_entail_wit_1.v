From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonPrefix FastFrame AddressNorm.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_1.
Proof. unfold test_neon_entail_wit_1;right;intros.
 subst. rewrite !Z.sub_diag. unfold a_prev_ptr,a_counter_ok. rewrite Z.eqb_refl.
 destruct(initial_cursors E PreH4)as[HT[HF[HO HI]]].
 destruct(a_initial_loop E PreH4)as[HOP HIP].
 assert(HP:0<env_pixels E)by(unfold pool_valid in PreH4;tauto).
 destruct(pool_valid_table E 0 PreH4 ltac:(lia))as[HA HX].
 rewrite !Z.add_0_r,<-HA,HT,HF,HO,HI,HOP,HIP. unfold a_rep.
 entailer_with ltac:(lia||assumption). right;rewrite Z.sub_diag;reflexivity.
Qed.
