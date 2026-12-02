From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts KernelOutputFacts RvvLane NeonKernelFacts.
Local Open Scope Z_scope.
Lemma neon_store_block : forall M b rows ch s Init k idx vl,
 0<=rows ->0<=vl ->0<=k ->0<=idx ->k+idx+vl<=ch ->Zlength Init=ch ->
 e1_C005 rows Init ->e1_inputs M b rows ch s ->
 (forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 ngen vl(fun j=>s32(lane j
   (map2 vl(fun a b=>w32(a+b))
     (ngen vl(fun j=>w32(Znth j(win_get idx vl(sublist k ch Init))0)))
     (e1_v32 M b s(k+idx)rows vl))))=
 e1_block M b rows s(k+idx)vl Init.
Proof.
 intros M b rows ch s Init k idx vl Hr Hv Hk Hi Hbound Hlen HC Hin HB.
 unfold map2,lane,win_get,e1_v32,e1_block;rewrite !neon_ngen_vgen.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite ?Zlength_vgen in Hj by lia;rewrite !Znth_vgen by lia.
   rewrite !Znth_sublist by(rewrite ?Zlength_sublist by lia;lia).
   replace(j+idx+k)with(k+idx+j)by lia.
   rewrite neon_s32_w32,e1_range_as_sum.
   apply e1_add_decode.
   apply(e1_result_bounds M b rows ch s Init(k+idx+j));try assumption;lia.
Qed.
Print Assumptions neon_store_block.
