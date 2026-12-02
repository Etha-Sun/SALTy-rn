From Coq Require Import ZArith Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C03Gemm Require Import GemmModel PackedHeap PackedFacts.
Local Open Scope Z_scope.
Lemma initial_prefix_bounds n depth W M:
 0<n ->0<=depth ->packed_wf n depth W M ->0<=Znth 0 M 0<=8.
Proof.
 intros HN HD HW.
 assert(HG:0<=0<group_count n depth).
 { unfold group_count,panel_count;assert(0<(n+7)/8)by(apply Z.div_str_pos;lia);nia. }
 pose proof(defined_prefix_bounds n depth W M 0 HN HD HG HW);lia.
Qed.
