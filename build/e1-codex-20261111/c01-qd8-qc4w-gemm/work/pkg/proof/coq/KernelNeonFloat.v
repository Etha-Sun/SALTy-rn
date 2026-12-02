From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelNeon.
Require Import VektoRvv.RvvModel NeonLib.NeonLib NeonLib.NeonLibFacts PipelineBridge Observation.
Local Open Scope Z_scope.
Lemma neon_vector_pipeline : forall ACC inv Sc Bi lo hi RM RF j,
 n_vmulq_f32_rel (n_vcvtq_f32_s32(n_vshrq_n_s32 ACC 4)) (n_vdupq_n_f32 inv) RM ->
 n_vfmaq_f32_rel (n_vld1q_f32 Bi) RM (n_vld1q_f32 Sc) RF ->
 0<=j<4 ->0<=lane j ACC<4294967296 ->
 lane_related
 (lane j (n_vminq_f32 (n_vmaxq_f32 RF (n_vdupq_n_f32 lo)) (n_vdupq_n_f32 hi)))
 (rvv_pipeline (lane j ACC) (VektoRvv.RvvModel.bits32 inv)
   (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0)))
   (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0)))
   (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi)).
Proof.
 intros ACC inv Sc Bi lo hi RM RF j HM HF Hj HA.
 apply n_vmulq_f32_rel_iff in HM.
 apply n_vfmaq_f32_rel_iff in HF;destruct HF as [HL HF];specialize(HF j Hj).
 destruct HM as [HM|HM];subst RM;
 unfold n_vminq_f32,n_vmaxq_f32,n_vdupq_n_f32,n_vmulq_f32,
 n_vcvtq_f32_s32,n_vshrq_n_s32,n_vld1q_f32,map1,map2,rep,lane in HF |- *;
 repeat rewrite Znth_ngen in HF |- * by lia;
 destruct HF as [HF|HF];rewrite HF;repeat rewrite Znth_ngen by lia.
 - change (lane_related (neon_pipeline false false (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi)) (rvv_pipeline (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi))).
   apply floating_pipeline_bridge;try assumption;apply VektoRvv.RvvModel.bits32_range.
 - change (lane_related (neon_pipeline false true (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi)) (rvv_pipeline (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi))).
   apply floating_pipeline_bridge;try assumption;apply VektoRvv.RvvModel.bits32_range.
 - change (lane_related (neon_pipeline true false (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi)) (rvv_pipeline (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi))).
   apply floating_pipeline_bridge;try assumption;apply VektoRvv.RvvModel.bits32_range.
 - change (lane_related (neon_pipeline true true (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi)) (rvv_pipeline (lane j ACC) (VektoRvv.RvvModel.bits32 inv) (VektoRvv.RvvModel.bits32(Znth j Sc (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32(Znth j Bi (VektoRvv.RvvModel.of32 0))) (VektoRvv.RvvModel.bits32 lo) (VektoRvv.RvvModel.bits32 hi))).
   apply floating_pipeline_bridge;try assumption;apply VektoRvv.RvvModel.bits32_range.

Qed.
Print Assumptions neon_vector_pipeline.
