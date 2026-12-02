From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib NeonLibV16Facts.
Require Import KernelMemoryFacts KernelOutputFacts RvvLane NeonKernelFacts.
Local Open Scope Z_scope.
Lemma neon_v32_lane : forall M b rows ch s col j,
 0<=rows<=16777216 ->0<=j<4 ->0<=col+j<ch+7 ->
 e1_inputs M b rows ch s ->(forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 n_vgetq_lane_s32(e1_v32 M b s col rows 4)j=
 e1_sum_rows M b s(col+j)(Z.to_nat rows).
Proof.
 intros M b rows ch s col j Hr Hj Hcol Hin HB.
 unfold n_vgetq_lane_s32,lane,e1_v32;rewrite Znth_vgen by lia.
 change(s32(w32(e1_range M b s(col+j)0 rows))=e1_sum_rows M b s(col+j)(Z.to_nat rows)).
 rewrite neon_s32_w32,e1_range_as_sum;apply read_output_exact.
 pose proof(e1_sum_rows_bound(Z.to_nat rows)M b s(col+j)(-128)127)as E.
 rewrite Z2Nat.id in E by lia.
 assert(HS:-128*rows<=e1_sum_rows M b s(col+j)(Z.to_nat rows)<=127*rows).
 { apply E;intros r Hrow;apply HB;apply Hin;lia. }
 lia.
Qed.
Lemma neon_v32_ext2_lane0 : forall M b rows ch s col,
 0<=rows<=16777216 ->0<=col+2<ch+7 ->
 e1_inputs M b rows ch s ->(forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 n_vgetq_lane_s32(n_vextq_s32(e1_v32 M b s col rows 4)(e1_v32 M b s col rows 4)2)0=
 e1_sum_rows M b s(col+2)(Z.to_nat rows).
Proof.
 intros M b rows ch s col Hr Hcol Hin HB.
 unfold n_vgetq_lane_s32 at 1;rewrite v16_vextq_s32_lane by lia.
 replace(0+2<?4)with true by reflexivity;cbn [Z.ltb].
 change(n_vgetq_lane_s32(e1_v32 M b s col rows 4)2=e1_sum_rows M b s(col+2)(Z.to_nat rows)).
 apply(neon_v32_lane M b rows ch s col 2);assumption||lia.
Qed.
Print Assumptions neon_v32_lane.
Print Assumptions neon_v32_ext2_lane0.
