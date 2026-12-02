From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel OutputMemory OutputWindows.
Local Open Scope Z_scope.
Definition output_window (W:list Z) (p n:Z) := NoDup W /\ forall j, 0<=j<n -> In (p+4*j) W.
Lemma all_o0c0 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o0c0 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hbase, Ho. rewrite <- (channel_zero (Output+Hs*output_y+4*Block*Cs) Cs (Cn-4*Block)) by lia.
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o0c0.
Lemma all_o0c1 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o0c1 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 assert (Hlane:o0c1=c04_channel o0c0 Cs c 1) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o0c1.
Lemma all_o0c2 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o0c2 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 assert (Hlane:o0c2=c04_channel o0c0 Cs c 2) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o0c2.
Lemma all_o0c3 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o0c3 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 assert (Hlane:o0c3=c04_channel o0c0 Cs c 3) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o0c3.
Lemma all_o1c0 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o1c0 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hbase, Ho.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: first [rewrite <- (channel_zero (Output+Hs*output_y+4*Block*Cs) Cs (Cn-4*Block)) by lia | rewrite <- (channel_zero (Output+Hs*(output_y+1)+4*Block*Cs) Cs (Cn-4*Block)) by lia].
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o1c0.
Lemma all_o1c1 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o1c1 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 assert (Hlane:o1c1=c04_channel o1c0 Cs c 1) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o1c1.
Lemma all_o1c2 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o1c2 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 assert (Hlane:o1c2=c04_channel o1c0 Cs c 2) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o1c2.
Lemma all_o1c3 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> output_owned W Output Hs Cs Cn Start End OW ->
 output_window W o1c3 OW.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 assert (Hlane:o1c3=c04_channel o1c0 Cs c 3) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 destruct Hown as [Hnd Hown].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 unfold output_window. split; [assumption|]. intros j Hj.
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_window; try exact Hownall; try lia.
Qed.
Print Assumptions all_o1c3.
