From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C03Gemm Require Import GemmModel PackedHeap.
From C03GemmGeometry Require Import FullModel.
Local Open Scope Z_scope.
Lemma group_panel_bounds : forall n k g,
 0<n -> 0<=k -> 0<=g<group_count n k ->
 0<=g/(k+1)<FullModel.panel_count n.
Proof.
 intros. split; [apply Z.div_pos;lia|].
 apply Z.div_lt_upper_bound; [lia|]. unfold group_count in H1.
 change (0<=g<GemmModel.panel_count n*(k+1)) in H1.
 change (g<(k+1)*GemmModel.panel_count n). nia.
Qed.
Lemma group_active_bounds : forall n k g,
 0<n -> 0<=k -> 0<=g<group_count n k -> 1<=group_active n k g<=8.
Proof.
 intros. pose proof (FullModel.panel_width_range n (g/(k+1)) H (group_panel_bounds n k g H H0 H1)).
 exact H2.
Qed.
Lemma defined_prefix_bounds : forall n k W M g,
 0<n -> 0<=k -> 0<=g<group_count n k -> packed_wf n k W M ->
 1<=Znth g M 0<=8.
Proof.
 intros n k W M g Hn Hk Hg [_ [_ HM]].
 specialize (HM g Hg). pose proof (group_active_bounds n k g Hn Hk Hg). lia.
Qed.
Lemma defined_prefix_length : forall n k W M g,
 0<n -> 0<=k -> 0<=g<group_count n k -> packed_wf n k W M ->
 Zlength (sublist (8*g) (8*g+Znth g M 0) W)=Znth g M 0.
Proof.
 intros n k W M g Hn Hk Hg WF. pose proof (defined_prefix_bounds n k W M g Hn Hk Hg WF) as B.
 destruct WF as [HW _]. rewrite Zlength_sublist by nia. lia.
Qed.
Lemma partial_load_valid : forall idx m L R,
 n_vld1q_f32_part_rel idx m L R ->
 Zlength R=4 /\ forall j,0<=j<4 -> 0<=lane j R<4294967296.
Proof.
 intros idx m L R H. unfold n_vld1q_f32_part_rel,relb_ld1q_part in H.
 apply andb_true_iff in H. destruct H as [HL H]. apply Z.eqb_eq in HL. split; [exact HL|].
 intros j Hj. rewrite forall_lanes_iff in H. specialize (H j Hj).
 apply andb_true_iff in H. destruct H as [Range _].
 apply andb_true_iff in Range. destruct Range as [Lo Hi].
 apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. lia.
Qed.
Set Printing All.
Print Assumptions group_panel_bounds.
Print Assumptions group_active_bounds.
Print Assumptions defined_prefix_bounds.
Print Assumptions defined_prefix_length.
Print Assumptions partial_load_valid.
