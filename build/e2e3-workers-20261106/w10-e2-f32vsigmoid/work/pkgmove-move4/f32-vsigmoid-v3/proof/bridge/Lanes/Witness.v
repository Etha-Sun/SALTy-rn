(* Non-emptiness witness for the lane-level theorem: the lane functions are evaluated on concrete inputs
   (not NaN-valued, not saturated) and agree, so the theorem is not about an empty/degenerate domain.
   sigmoid(1.0f) = 0x3F3B26A8 = 0.7310586, sigmoid(-1.0f) = 0x3E8BAFD1 = 0.26894143. *)
From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase AvxLanes RvvLanes SigmoidLanes.
Local Open Scope Z_scope.

Lemma witness_pos : avx_lane (of32 1065353216) = rvv_lane (of32 1065353216)
  /\ bits32 (avx_lane (of32 1065353216)) = 1060841128.
Proof. split; [apply avx_lane_eq_rvv_lane | vm_compute; reflexivity]. Qed.

Lemma witness_neg : avx_lane (of32 3212836864) = rvv_lane (of32 3212836864)
  /\ bits32 (avx_lane (of32 3212836864)) = 1049211569.
Proof. split; [apply avx_lane_eq_rvv_lane | vm_compute; reflexivity]. Qed.

Lemma witness_nonempty : exists x : fp32, avx_lane x = rvv_lane x /\ bits32 (avx_lane x) <> bits32 (of32 0).
Proof.
  exists (of32 1065353216). split; [apply avx_lane_eq_rvv_lane|].
  destruct witness_pos as [_ Hv]. rewrite Hv.
  rewrite bits32_of32 by (unfold M32; lia).
  discriminate.
Qed.
