From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonIndex FrameSupport.
From MainNeon Require Import neon_goal.
Import ListNotations Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_which_implies_wit_30.
Proof. unfold test_neon_which_implies_wit_30;right;intros.
 assert(HT:0<=a_tail2 c)by(unfold a_tail2;destruct(Z.land c 2 =? 0);lia).
 assert(Hrange:0<=NeonPoolEnv.N.lane(a_tail2 c)I_2<4294967296).
 { eapply a_index_lane_range;try eassumption;lia. }
 assert(HX:[NeonPoolEnv.N.lane(a_tail2 c)I_2]=result_indices E(env_pixels E-output_pixels)(a_rows E(pooling_elements-k))(channels-c+a_tail2 c)1).
 { rewrite <-a_store_one_index. exact(a_store_result_indices E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c)c V_2 I_2 (a_tail2 c)1 HT ltac:(lia)ltac:(lia)PreH23). }
 destruct(pool_valid_output E(env_pixels E-output_pixels)PreH1 ltac:(lia))as[H1[H2[H3[HA[HI HE]]]]].
 assert(HB:bounded_buffer(env_ibase E)(Zlength(env_I E))4)by(unfold pool_valid in PreH1;tauto).
 unfold bounded_buffer in HB.
 assert(Haddr:index_at E(env_pixels E-output_pixels)+4*(channels-c+a_tail2 c)=env_ibase E+(index_ix E(env_pixels E-output_pixels)+(channels-c+a_tail2 c))*4)by lia.
 subst i. rewrite a_store_one_bytes,UCharArray.undef_full_empty,Haddr.
 prop_apply(uint_frame_word_valid(env_ibase E)(Zlength(env_I E))(a_index E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c+a_tail2 c))(index_ix E(env_pixels E-output_pixels)+(channels-c+a_tail2 c))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 Intros.
 sep_apply(bytes_as_uint_at(env_ibase E+(index_ix E(env_pixels E-output_pixels)+(channels-c+a_tail2 c))*4)(NeonPoolEnv.N.lane(a_tail2 c)I_2)ltac:(assumption) Hrange).
 pose proof(a_index_store E(env_pixels E-output_pixels)(pooling_elements-k)(channels-c+a_tail2 c)1 [NeonPoolEnv.N.lane(a_tail2 c)I_2] PreH1 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)HX)as HS.
 rewrite Haddr in HS. sep_apply HS. opaque_arrays;entailer!.
Qed.
