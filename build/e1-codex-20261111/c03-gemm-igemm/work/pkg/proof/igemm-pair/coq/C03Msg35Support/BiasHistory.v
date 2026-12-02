From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C03Gemm Require Import GemmModel PackedHeap PackedFacts.
Require Import C03Msg35Support.PartialWitness.
Local Open Scope Z_scope.
Definition initial_load (idx:Z)(W:list fp32)(M:list Z):list Z :=
 n_vld1q_f32(win_get idx 4(sublist 0(Znth 0 M 0)W)).
Lemma initial_load_rel n depth W M idx:
 0<n ->0<=depth ->packed_wf n depth W M ->0<=idx ->
 n_vld1q_f32_part_rel idx (Znth 0 M 0)(sublist 0(Znth 0 M 0)W)(initial_load idx W M) /\
 n_vld1q_f32_mix_rel idx(some_pre(sublist 0(Znth 0 M 0)W)(8-Znth 0 M 0))(initial_load idx W M).
Proof.
 intros HN HD HW HI.
 assert(HG:0<=0<group_count n depth).
 { unfold group_count,panel_count;assert(0<(n+7)/8)by(apply Z.div_str_pos;lia);nia. }
 pose proof(defined_prefix_length n depth W M 0 HN HD HG HW)as HL.
 change(Zlength(sublist 0(Znth 0 M 0)W)=Znth 0 M 0)in HL.
 unfold initial_load;pose proof(partial_load_witness idx(Znth 0 M 0)(sublist 0(Znth 0 M 0)W)HI)as HP.
 split;[exact HP|apply(ld1q_f32_mix_iff_part idx(Znth 0 M 0)(8-Znth 0 M 0)(sublist 0(Znth 0 M 0)W)_ HL HI);exact HP].
Qed.
