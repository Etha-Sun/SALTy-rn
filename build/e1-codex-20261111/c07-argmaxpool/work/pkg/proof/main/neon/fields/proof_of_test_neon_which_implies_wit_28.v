From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonMemory FrameSupport NeonTail.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_which_implies_wit_28.
Proof. unfold test_neon_which_implies_wit_28;right;intros.
 assert(HT:0<=a_tail2 c)by(unfold a_tail2;destruct(Z.land c 2 =? 0);lia). subst o. assert(HX:NeonLib.n_vst1_lane_f32(a_half V_2 c)0=result_values E(env_pixels E-output_pixels)(a_rows E(pooling_elements-k))(channels-c+a_tail2 c)1).
 { rewrite a_store_one_float. pose proof(a_store_result_values E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c)c V_2 I_2 (a_tail2 c) 1 ltac:(lia)ltac:(lia)ltac:(lia)PreH23)as H. exact H. }
 pose proof(a_output_store E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c+a_tail2 c)1 (NeonLib.n_vst1_lane_f32(a_half V_2 c)0)PreH1 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)HX)as HS.
 rewrite FloatArray.undef_full_empty.
 sep_apply HS. opaque_arrays;entailer!.
Qed.
