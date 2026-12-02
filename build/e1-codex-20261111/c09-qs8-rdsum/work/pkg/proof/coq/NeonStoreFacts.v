From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts KernelOutputFacts NeonKernelFacts NeonOutputFacts.
Local Open Scope Z_scope.
Lemma neon_v32_low2 : forall M b s col rows,
 n_vget_low_s32(e1_v32 M b s col rows 4)=e1_v32 M b s col rows 2.
Proof.
 intros;unfold n_vget_low_s32,e1_v32,lane;rewrite !neon_ngen_vgen.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia;rewrite !Znth_vgen by lia;reflexivity.
Qed.
Lemma neon_store_low2 : forall M b rows ch s Init k,
 0<=rows ->0<=k ->k+2<=ch ->Zlength Init=ch ->e1_C005 rows Init ->
 e1_inputs M b rows ch s ->(forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 n_vst1_s32(n_vadd_s32(n_vld1_s32(win_get 0 2(sublist k ch Init)))
 (n_vget_low_s32(e1_v32 M b s k rows 4)))=e1_block M b rows s k 2 Init.
Proof.
 intros M b rows ch s Init k Hr Hk Hbound Hlen HC Hin HB.
 rewrite neon_v32_low2.
 unfold n_vst1_s32,n_vadd_s32,n_vld1_s32,lane.
 pose proof(neon_store_block M b rows ch s Init k 0 2 Hr ltac:(lia)Hk ltac:(lia)ltac:(lia)Hlen HC Hin HB)as E.
 rewrite Z.add_0_r in E;exact E.
Qed.
Lemma e1_block_one : forall M b rows s col Init,
 e1_block M b rows s col 1 Init=
 (Znth col Init 0+e1_sum_rows M b s col(Z.to_nat rows))::nil.
Proof. intros;unfold e1_block,vgen;change ((Znth (col+0) Init 0+e1_sum_rows M b s (col+0)(Z.to_nat rows))::nil=(Znth col Init 0+e1_sum_rows M b s col(Z.to_nat rows))::nil);rewrite Z.add_0_r;reflexivity. Qed.
Lemma replace_zero_one : forall (L:list Z) v,
 Zlength L=1 ->replace_Znth 0 v L=v::nil.
Proof.
 intros L v HL;destruct L as[|a L];[cbn in HL;lia|].
 destruct L as[|a' L];[reflexivity|rewrite !Zlength_cons in HL;pose proof(Zlength_nonneg L);lia].
Qed.
Print Assumptions neon_v32_low2.
Print Assumptions neon_store_low2.
Print Assumptions e1_block_one.
Print Assumptions replace_zero_one.
