From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonMemory FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_which_implies_wit_26.
Proof. unfold test_neon_which_implies_wit_26;right;intros.
 subst i. assert(HX:NeonLib.n_vst1_u32(NeonLib.n_vget_low_u32 I_2)=result_indices E(env_pixels E-output_pixels)(a_rows E(pooling_elements-k))(channels-c)2).
 { rewrite a_store_low_index. pose proof(a_store_result_indices E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c)c V_2 I_2 0 2 ltac:(lia)ltac:(lia)ltac:(lia)PreH23)as H. rewrite Z.add_0_r in H;exact H. }
 pose proof(a_index_store E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c)2 (NeonLib.n_vst1_u32(NeonLib.n_vget_low_u32 I_2))PreH1 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)HX)as HS.
 rewrite UIntArray.undef_full_empty.
 sep_apply HS. opaque_arrays;entailer!.
Qed.
