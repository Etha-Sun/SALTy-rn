From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
From C03Gemm Require Import GemmModel PackedHeap.
From NeonLib Require Import NeonLib.
Require Import RvvVector C03Msg27Support.RvvPacked.
Local Open Scope Z_scope.
Theorem packed_fma_at : forall vl n k b d col A W M C TB TC,
 col=8*b -> 0<n ->0<=k ->0<=b<panel_count n ->0<=d<k ->0<=vl<=8 ->
 packed_wf n k W M ->rvv_acc_vec vl n k d col A W C ->
 rvv_acc_vec vl n k (d+1) col A W
 (rv_vfmacc_vf_list vl C
  (rv_vle_f32_list vl
   (sublist 0 (Znth (b*(k+1)+1+d) M 0)
    (sublist (8*(b*(k+1)+1+d))
     (8*(b*(k+1)+1+d)+Znth (b*(k+1)+1+d) M 0) W))++TB)
  (ibits A d)++TC).
Proof.
 intros vl n k b d col A W M C TB TC HC Hn Hk Hb Hd Hv WF HA.
 eapply fma_active_vec;[lia|exact HA|].
 rewrite HC. replace (8*b)with(8*b+0)by ring.
 apply rvv_packed_weight_vec;assumption||lia.
Qed.
Print Assumptions packed_fma_at.
