From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Definition c_round_down (n q:Z) := Z.land n (Z.lnot (q-1)).
Definition c_doz (a b:Z) := Z.max (a-b) 0.
Definition c04_u64 (z:Z) := z mod (2^64).
Definition c04_output1 (output hs y finish:Z) :=
 if Z.ltb finish (y+2) then output+hs*y else output+hs*(y+1).
Definition c04_channel (base cs channels lane:Z) :=
 base+cs*Z.min lane (channels-1).
Definition c04_rows (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1:Z) : Prop :=
  input_height_stride=12*N /\
  input_width_increment=c04_u64(12*c_round_down N 4) /\
  output_width=(N+1)/2 /\
  output_channel_increment=c04_u64(4*Cs-4*((N+1)/2)) /\
  Start<=output_y /\
  output_y<End /\
  (output_y-Start) mod 2=0 /\
  input_y2=2*output_y+2-Top /\
  input_y4=2*output_y+4-Top /\
  output0=Output+Hs*output_y /\
  output1=c04_output1 Output Hs output_y End /\
  i0=row_base Input Zero H N (2*output_y-Top+0) /\
  i1=row_base Input Zero H N (2*output_y-Top+1) /\
  i2=row_base Input Zero H N (2*output_y-Top+2) /\
  i3=row_base Input Zero H N (2*output_y-Top+3) /\
  i4=row_base Input Zero H N (2*output_y-Top+4).
Definition c04_channels (Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3:Z) : Prop :=
  exists Block:Z, c04_rows Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 /\
  0<=Block /\
  4*Block<Cn /\
  c=Cn-4*Block /\
  w=Weights+448*Block /\
  o0c0=output0+4*Block*Cs /\
  o0c1=c04_channel o0c0 Cs c 1 /\
  o0c2=c04_channel o0c0 Cs c 2 /\
  o0c3=c04_channel o0c0 Cs c 3 /\
  o1c0=output1+4*Block*Cs /\
  o1c1=c04_channel o1c0 Cs c 1 /\
  o1c2=c04_channel o1c0 Cs c 2 /\
  o1c3=c04_channel o1c0 Cs c 3.
Lemma rows_of_channels : forall Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3,
 c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1 w c o0c0 o0c1 o0c2 o0c3 o1c0 o1c1 o1c2 o1c3 -> c04_rows Input Zero Weights Output H N Top Cn Hs Cs Start End input_height_stride input_width_increment output_width output_channel_increment output_y input_y2 input_y4 i0 i1 i2 i3 i4 output0 output1.
Proof. intros; unfold c04_channels in *; match goal with Hyp : exists _, _ |- _ => destruct Hyp as [Block [Hr _]]; exact Hr end. Qed.
Print Assumptions rows_of_channels.
Definition c04_progress (F:ROMap) (O OC:OutState)
 (Input Zero Weights Output H N Top Cn Hs Cs Start End Y Done:Z) (Lo Hi:fp32) : Prop :=
 let rows := named_A F O Input Zero Weights Output H N Top Cn Hs Cs Start Y
   (bits_of_fp32 Lo) (bits_of_fp32 Hi) in
 let partial := final_state
   (fun c y x => result_A F Input Zero Weights H N Top Cn c y x
     (bits_of_fp32 Lo) (bits_of_fp32 Hi))
   rows Output Hs Cs (Z.min Done Cn) Y (Z.min (Y+2) End) ((N+1)/2) in
 state_related OC partial.
