From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel OutputMemory.
Local Open Scope Z_scope.
Lemma channel_zero : forall p cs c, 0<c -> c04_channel p cs c 0=p.
Proof. intros; unfold c04_channel. rewrite Z.min_l by lia. ring. Qed.
Lemma owned_channel_two : forall W output hs cs channels start finish ow block lane row,
 output_owned W output hs cs channels start finish ow ->
 0<=block -> 4*block<channels -> 0<=lane -> start<=row<finish -> 2<=ow ->
 In (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane) W /\
 In (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane+4) W.
Proof.
 intros W output hs cs channels start finish ow block lane row Hown Hb Hc Hl Hr Hw.
 split.
 - replace (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane)
    with (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane+4*0) by ring.
   eapply owned_channel_window; try eassumption; lia.
 - replace (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane+4)
    with (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane+4*1) by ring.
   eapply owned_channel_window; try eassumption; lia.
Qed.
Lemma windows_o0c0 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o0c0 W /\ In (o0c0+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hbase, Ho. rewrite <- (channel_zero _ Cs (Cn-4*Block)) by lia.
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o0c0.
Lemma windows_o0c1 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o0c1 W /\ In (o0c1+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 assert (Hlane:o0c1=c04_channel o0c0 Cs c 1) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o0c1.
Lemma windows_o0c2 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o0c2 W /\ In (o0c2+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 assert (Hlane:o0c2=c04_channel o0c0 Cs c 2) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o0c2.
Lemma windows_o0c3 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o0c3 W /\ In (o0c3+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o0c0=output0+4*Block*Cs) by tauto.
 assert (Hlane:o0c3=c04_channel o0c0 Cs c 3) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output0=Output+Hs*output_y) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o0c3.
Lemma windows_o1c0 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o1c0 W /\ In (o1c0+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hbase, Ho. rewrite <- (channel_zero _ Cs (Cn-4*Block)) by lia.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o1c0.
Lemma windows_o1c1 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o1c1 W /\ In (o1c1+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 assert (Hlane:o1c1=c04_channel o1c0 Cs c 1) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o1c1.
Lemma windows_o1c2 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o1c2 W /\ In (o1c2+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 assert (Hlane:o1c2=c04_channel o1c0 Cs c 2) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o1c2.
Lemma windows_o1c3 : forall (W:list Z) (OW:Z) (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z),
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 ->
 output_owned W Output Hs Cs Cn Start End OW -> 2<=OW ->
 NoDup W /\ In o1c3 W /\ In (o1c3+4) W.
Proof.
 intros W OW Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 Hchan Hown HN.
 unfold c04_channels in Hchan. destruct Hchan as [Block [Hr Hch]].
 assert (Hb:0<=Block) by tauto.
 assert (Hbc:4*Block<Cn) by tauto.
 assert (Hce:c=Cn-4*Block) by tauto.
 assert (Hbase:o1c0=output1+4*Block*Cs) by tauto.
 assert (Hlane:o1c3=c04_channel o1c0 Cs c 3) by tauto.
 unfold c04_rows in Hr.
 assert (Hy:Start<=output_y<End) by tauto.
 assert (Hw:2<=OW) by assumption.
 destruct Hown as [Hnd Hown]. split; [assumption|].
 assert (Hownall:output_owned W Output Hs Cs Cn Start End OW) by (split; assumption).
 assert (Ho:output1=c04_output1 Output Hs output_y End) by tauto.
 rewrite Hlane, Hbase, Ho, Hce.
 unfold c04_output1. destruct (Z.ltb_spec End (output_y+2)).
 all: eapply owned_channel_two; try exact Hownall; try lia.
Qed.
Print Assumptions windows_o1c3.
