(* Derived active-lane semantics of exact original RVV histories. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model Memory.
From C04Rvv Require Import ActiveFacts MaskFacts MaskCast InputFacts LiftFacts.
From C04RvvSmall Require Import MergeB.
Local Open Scope Z_scope.
Local Opaque rv_ffma rv_fmax rv_fmin pixel_B.
Definition sem_IX (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=u32(2*(X+j)+0-1).

Definition sem_r0 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=0.

Definition sem_r2 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*0))).

Definition sem_r4 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*1))).

Definition sem_r6 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*2))).

Definition sem_r8 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*3))).

Definition sem_r10 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*0))).

Definition sem_r12 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*1))).

Definition sem_r14 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*2))).

Definition sem_r16 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=(bits32(get F (Weights+448*B+4*3))).

Definition sem_r18 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_sge32(u32(2*(X+j)+0-1))0.

Definition sem_r20 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_slt32(u32(2*(X+j)+0-1))(Model.s32 N).

Definition sem_r22 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=if b_mask N(2*(X+j)+0-1)then 1 else 0.

Definition sem_r24 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=u32(2*(X+j)+1-1).

Definition sem_r26 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_sge32(u32(2*(X+j)+1-1))0.

Definition sem_r28 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_slt32(u32(2*(X+j)+1-1))(Model.s32 N).

Definition sem_r30 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=if b_mask N(2*(X+j)+1-1)then 1 else 0.

Definition sem_r32 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=u32(2*(X+j)+2-1).

Definition sem_r34 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_sge32(u32(2*(X+j)+2-1))0.

Definition sem_r36 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_slt32(u32(2*(X+j)+2-1))(Model.s32 N).

Definition sem_r38 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=if b_mask N(2*(X+j)+2-1)then 1 else 0.

Definition sem_r42 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+0)) X 0 0 j.

Definition sem_r43 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+0)) X 0 1 j.

Definition sem_r44 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+0)) X 0 2 j.

Definition sem_r45 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+0)) X 1 0 j.

Definition sem_r46 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+0)) X 1 1 j.

Definition sem_r47 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+0)) X 1 2 j.

Definition sem_r48 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 0 0 j.

Definition sem_r50 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 0 1 j.

Definition sem_r52 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 0 2 j.

Definition sem_r54 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 1 0 j.

Definition sem_r56 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 1 1 j.

Definition sem_r58 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 1 2 j.

Definition sem_r60 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+0))X 2 0 j.

Definition sem_r62 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 2 0 j.

Definition sem_r64 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+0))X 2 1 j.

Definition sem_r66 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 2 1 j.

Definition sem_r68 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+0))X 2 2 j.

Definition sem_r70 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+0))N X 2 2 j.

Definition sem_r74 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+1)) X 0 0 j.

Definition sem_r75 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+1)) X 0 1 j.

Definition sem_r76 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+1)) X 0 2 j.

Definition sem_r77 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+1)) X 1 0 j.

Definition sem_r78 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+1)) X 1 1 j.

Definition sem_r79 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+1)) X 1 2 j.

Definition sem_r80 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*4))) (sem_r48 F Input Zero Weights H N Top Y B X j) (sem_r2 F Input Zero Weights H N Top Y B X j).

Definition sem_r82 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*5))) (sem_r48 F Input Zero Weights H N Top Y B X j) (sem_r4 F Input Zero Weights H N Top Y B X j).

Definition sem_r84 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*6))) (sem_r48 F Input Zero Weights H N Top Y B X j) (sem_r6 F Input Zero Weights H N Top Y B X j).

Definition sem_r86 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*7))) (sem_r48 F Input Zero Weights H N Top Y B X j) (sem_r8 F Input Zero Weights H N Top Y B X j).

Definition sem_r88 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*16))) (sem_r50 F Input Zero Weights H N Top Y B X j) (sem_r80 F Input Zero Weights H N Top Y B X j).

Definition sem_r90 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*17))) (sem_r50 F Input Zero Weights H N Top Y B X j) (sem_r82 F Input Zero Weights H N Top Y B X j).

Definition sem_r92 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*18))) (sem_r50 F Input Zero Weights H N Top Y B X j) (sem_r84 F Input Zero Weights H N Top Y B X j).

Definition sem_r94 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*19))) (sem_r50 F Input Zero Weights H N Top Y B X j) (sem_r86 F Input Zero Weights H N Top Y B X j).

Definition sem_r96 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*28))) (sem_r52 F Input Zero Weights H N Top Y B X j) (sem_r88 F Input Zero Weights H N Top Y B X j).

Definition sem_r98 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*29))) (sem_r52 F Input Zero Weights H N Top Y B X j) (sem_r90 F Input Zero Weights H N Top Y B X j).

Definition sem_r100 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*30))) (sem_r52 F Input Zero Weights H N Top Y B X j) (sem_r92 F Input Zero Weights H N Top Y B X j).

Definition sem_r102 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*31))) (sem_r52 F Input Zero Weights H N Top Y B X j) (sem_r94 F Input Zero Weights H N Top Y B X j).

Definition sem_r104 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 0 0 j.

Definition sem_r106 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 0 1 j.

Definition sem_r108 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 0 2 j.

Definition sem_r110 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*40))) (sem_r54 F Input Zero Weights H N Top Y B X j) (sem_r96 F Input Zero Weights H N Top Y B X j).

Definition sem_r112 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*41))) (sem_r54 F Input Zero Weights H N Top Y B X j) (sem_r98 F Input Zero Weights H N Top Y B X j).

Definition sem_r114 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*42))) (sem_r54 F Input Zero Weights H N Top Y B X j) (sem_r100 F Input Zero Weights H N Top Y B X j).

Definition sem_r116 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*43))) (sem_r54 F Input Zero Weights H N Top Y B X j) (sem_r102 F Input Zero Weights H N Top Y B X j).

Definition sem_r118 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*52))) (sem_r56 F Input Zero Weights H N Top Y B X j) (sem_r110 F Input Zero Weights H N Top Y B X j).

Definition sem_r120 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*53))) (sem_r56 F Input Zero Weights H N Top Y B X j) (sem_r112 F Input Zero Weights H N Top Y B X j).

Definition sem_r122 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*54))) (sem_r56 F Input Zero Weights H N Top Y B X j) (sem_r114 F Input Zero Weights H N Top Y B X j).

Definition sem_r124 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*55))) (sem_r56 F Input Zero Weights H N Top Y B X j) (sem_r116 F Input Zero Weights H N Top Y B X j).

Definition sem_r126 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*64))) (sem_r58 F Input Zero Weights H N Top Y B X j) (sem_r118 F Input Zero Weights H N Top Y B X j).

Definition sem_r128 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*65))) (sem_r58 F Input Zero Weights H N Top Y B X j) (sem_r120 F Input Zero Weights H N Top Y B X j).

Definition sem_r130 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*66))) (sem_r58 F Input Zero Weights H N Top Y B X j) (sem_r122 F Input Zero Weights H N Top Y B X j).

Definition sem_r132 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*67))) (sem_r58 F Input Zero Weights H N Top Y B X j) (sem_r124 F Input Zero Weights H N Top Y B X j).

Definition sem_r134 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 1 0 j.

Definition sem_r136 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 1 1 j.

Definition sem_r138 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 1 2 j.

Definition sem_r140 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*76))) (sem_r62 F Input Zero Weights H N Top Y B X j) (sem_r126 F Input Zero Weights H N Top Y B X j).

Definition sem_r142 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*77))) (sem_r62 F Input Zero Weights H N Top Y B X j) (sem_r128 F Input Zero Weights H N Top Y B X j).

Definition sem_r144 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*78))) (sem_r62 F Input Zero Weights H N Top Y B X j) (sem_r130 F Input Zero Weights H N Top Y B X j).

Definition sem_r146 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*79))) (sem_r62 F Input Zero Weights H N Top Y B X j) (sem_r132 F Input Zero Weights H N Top Y B X j).

Definition sem_r148 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*88))) (sem_r66 F Input Zero Weights H N Top Y B X j) (sem_r140 F Input Zero Weights H N Top Y B X j).

Definition sem_r150 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*89))) (sem_r66 F Input Zero Weights H N Top Y B X j) (sem_r142 F Input Zero Weights H N Top Y B X j).

Definition sem_r152 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*90))) (sem_r66 F Input Zero Weights H N Top Y B X j) (sem_r144 F Input Zero Weights H N Top Y B X j).

Definition sem_r154 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*91))) (sem_r66 F Input Zero Weights H N Top Y B X j) (sem_r146 F Input Zero Weights H N Top Y B X j).

Definition sem_r156 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+1))X 2 0 j.

Definition sem_r158 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 2 0 j.

Definition sem_r160 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+1))X 2 1 j.

Definition sem_r162 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 2 1 j.

Definition sem_r164 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+1))X 2 2 j.

Definition sem_r166 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+1))N X 2 2 j.

Definition sem_r168 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*100))) (sem_r70 F Input Zero Weights H N Top Y B X j) (sem_r148 F Input Zero Weights H N Top Y B X j).

Definition sem_r170 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*101))) (sem_r70 F Input Zero Weights H N Top Y B X j) (sem_r150 F Input Zero Weights H N Top Y B X j).

Definition sem_r172 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*102))) (sem_r70 F Input Zero Weights H N Top Y B X j) (sem_r152 F Input Zero Weights H N Top Y B X j).

Definition sem_r174 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*103))) (sem_r70 F Input Zero Weights H N Top Y B X j) (sem_r154 F Input Zero Weights H N Top Y B X j).

Definition sem_r178 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+2)) X 0 0 j.

Definition sem_r179 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+2)) X 0 1 j.

Definition sem_r180 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+2)) X 0 2 j.

Definition sem_r181 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+2)) X 1 0 j.

Definition sem_r182 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+2)) X 1 1 j.

Definition sem_r183 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+2)) X 1 2 j.

Definition sem_r184 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*8))) (sem_r104 F Input Zero Weights H N Top Y B X j) (sem_r168 F Input Zero Weights H N Top Y B X j).

Definition sem_r186 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*9))) (sem_r104 F Input Zero Weights H N Top Y B X j) (sem_r170 F Input Zero Weights H N Top Y B X j).

Definition sem_r188 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*10))) (sem_r104 F Input Zero Weights H N Top Y B X j) (sem_r172 F Input Zero Weights H N Top Y B X j).

Definition sem_r190 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*11))) (sem_r104 F Input Zero Weights H N Top Y B X j) (sem_r174 F Input Zero Weights H N Top Y B X j).

Definition sem_r192 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*20))) (sem_r106 F Input Zero Weights H N Top Y B X j) (sem_r184 F Input Zero Weights H N Top Y B X j).

Definition sem_r194 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*21))) (sem_r106 F Input Zero Weights H N Top Y B X j) (sem_r186 F Input Zero Weights H N Top Y B X j).

Definition sem_r196 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*22))) (sem_r106 F Input Zero Weights H N Top Y B X j) (sem_r188 F Input Zero Weights H N Top Y B X j).

Definition sem_r198 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*23))) (sem_r106 F Input Zero Weights H N Top Y B X j) (sem_r190 F Input Zero Weights H N Top Y B X j).

Definition sem_r200 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*32))) (sem_r108 F Input Zero Weights H N Top Y B X j) (sem_r192 F Input Zero Weights H N Top Y B X j).

Definition sem_r202 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*33))) (sem_r108 F Input Zero Weights H N Top Y B X j) (sem_r194 F Input Zero Weights H N Top Y B X j).

Definition sem_r204 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*34))) (sem_r108 F Input Zero Weights H N Top Y B X j) (sem_r196 F Input Zero Weights H N Top Y B X j).

Definition sem_r206 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*35))) (sem_r108 F Input Zero Weights H N Top Y B X j) (sem_r198 F Input Zero Weights H N Top Y B X j).

Definition sem_r208 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 0 0 j.

Definition sem_r210 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 0 1 j.

Definition sem_r212 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 0 2 j.

Definition sem_r214 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*44))) (sem_r134 F Input Zero Weights H N Top Y B X j) (sem_r200 F Input Zero Weights H N Top Y B X j).

Definition sem_r216 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*45))) (sem_r134 F Input Zero Weights H N Top Y B X j) (sem_r202 F Input Zero Weights H N Top Y B X j).

Definition sem_r218 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*46))) (sem_r134 F Input Zero Weights H N Top Y B X j) (sem_r204 F Input Zero Weights H N Top Y B X j).

Definition sem_r220 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*47))) (sem_r134 F Input Zero Weights H N Top Y B X j) (sem_r206 F Input Zero Weights H N Top Y B X j).

Definition sem_r222 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*56))) (sem_r136 F Input Zero Weights H N Top Y B X j) (sem_r214 F Input Zero Weights H N Top Y B X j).

Definition sem_r224 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*57))) (sem_r136 F Input Zero Weights H N Top Y B X j) (sem_r216 F Input Zero Weights H N Top Y B X j).

Definition sem_r226 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*58))) (sem_r136 F Input Zero Weights H N Top Y B X j) (sem_r218 F Input Zero Weights H N Top Y B X j).

Definition sem_r228 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*59))) (sem_r136 F Input Zero Weights H N Top Y B X j) (sem_r220 F Input Zero Weights H N Top Y B X j).

Definition sem_r230 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*68))) (sem_r138 F Input Zero Weights H N Top Y B X j) (sem_r222 F Input Zero Weights H N Top Y B X j).

Definition sem_r232 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*69))) (sem_r138 F Input Zero Weights H N Top Y B X j) (sem_r224 F Input Zero Weights H N Top Y B X j).

Definition sem_r234 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*70))) (sem_r138 F Input Zero Weights H N Top Y B X j) (sem_r226 F Input Zero Weights H N Top Y B X j).

Definition sem_r236 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*71))) (sem_r138 F Input Zero Weights H N Top Y B X j) (sem_r228 F Input Zero Weights H N Top Y B X j).

Definition sem_r238 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 1 0 j.

Definition sem_r240 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 1 1 j.

Definition sem_r242 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 1 2 j.

Definition sem_r244 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*80))) (sem_r158 F Input Zero Weights H N Top Y B X j) (sem_r230 F Input Zero Weights H N Top Y B X j).

Definition sem_r246 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*81))) (sem_r158 F Input Zero Weights H N Top Y B X j) (sem_r232 F Input Zero Weights H N Top Y B X j).

Definition sem_r248 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*82))) (sem_r158 F Input Zero Weights H N Top Y B X j) (sem_r234 F Input Zero Weights H N Top Y B X j).

Definition sem_r250 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*83))) (sem_r158 F Input Zero Weights H N Top Y B X j) (sem_r236 F Input Zero Weights H N Top Y B X j).

Definition sem_r252 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*92))) (sem_r162 F Input Zero Weights H N Top Y B X j) (sem_r244 F Input Zero Weights H N Top Y B X j).

Definition sem_r254 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*93))) (sem_r162 F Input Zero Weights H N Top Y B X j) (sem_r246 F Input Zero Weights H N Top Y B X j).

Definition sem_r256 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*94))) (sem_r162 F Input Zero Weights H N Top Y B X j) (sem_r248 F Input Zero Weights H N Top Y B X j).

Definition sem_r258 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*95))) (sem_r162 F Input Zero Weights H N Top Y B X j) (sem_r250 F Input Zero Weights H N Top Y B X j).

Definition sem_r260 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+2))X 2 0 j.

Definition sem_r262 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 2 0 j.

Definition sem_r264 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+2))X 2 1 j.

Definition sem_r266 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 2 1 j.

Definition sem_r268 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+2))X 2 2 j.

Definition sem_r270 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+2))N X 2 2 j.

Definition sem_r272 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*104))) (sem_r166 F Input Zero Weights H N Top Y B X j) (sem_r252 F Input Zero Weights H N Top Y B X j).

Definition sem_r274 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*105))) (sem_r166 F Input Zero Weights H N Top Y B X j) (sem_r254 F Input Zero Weights H N Top Y B X j).

Definition sem_r276 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*106))) (sem_r166 F Input Zero Weights H N Top Y B X j) (sem_r256 F Input Zero Weights H N Top Y B X j).

Definition sem_r278 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*107))) (sem_r166 F Input Zero Weights H N Top Y B X j) (sem_r258 F Input Zero Weights H N Top Y B X j).

Definition sem_r282 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+3)) X 0 0 j.

Definition sem_r283 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+3)) X 0 1 j.

Definition sem_r284 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+3)) X 0 2 j.

Definition sem_r285 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+3)) X 1 0 j.

Definition sem_r286 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+3)) X 1 1 j.

Definition sem_r287 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+3)) X 1 2 j.

Definition sem_r288 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*12))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r272 F Input Zero Weights H N Top Y B X j).

Definition sem_r290 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*4))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r10 F Input Zero Weights H N Top Y B X j).

Definition sem_r292 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*13))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r274 F Input Zero Weights H N Top Y B X j).

Definition sem_r294 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*5))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r12 F Input Zero Weights H N Top Y B X j).

Definition sem_r296 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*14))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r276 F Input Zero Weights H N Top Y B X j).

Definition sem_r298 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*6))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r14 F Input Zero Weights H N Top Y B X j).

Definition sem_r300 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*15))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r278 F Input Zero Weights H N Top Y B X j).

Definition sem_r302 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*7))) (sem_r208 F Input Zero Weights H N Top Y B X j) (sem_r16 F Input Zero Weights H N Top Y B X j).

Definition sem_r304 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*24))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r288 F Input Zero Weights H N Top Y B X j).

Definition sem_r306 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*16))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r290 F Input Zero Weights H N Top Y B X j).

Definition sem_r308 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*25))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r292 F Input Zero Weights H N Top Y B X j).

Definition sem_r310 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*17))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r294 F Input Zero Weights H N Top Y B X j).

Definition sem_r312 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*26))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r296 F Input Zero Weights H N Top Y B X j).

Definition sem_r314 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*18))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r298 F Input Zero Weights H N Top Y B X j).

Definition sem_r316 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*27))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r300 F Input Zero Weights H N Top Y B X j).

Definition sem_r318 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*19))) (sem_r210 F Input Zero Weights H N Top Y B X j) (sem_r302 F Input Zero Weights H N Top Y B X j).

Definition sem_r320 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*36))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r304 F Input Zero Weights H N Top Y B X j).

Definition sem_r322 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*28))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r306 F Input Zero Weights H N Top Y B X j).

Definition sem_r324 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*37))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r308 F Input Zero Weights H N Top Y B X j).

Definition sem_r326 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*29))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r310 F Input Zero Weights H N Top Y B X j).

Definition sem_r328 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*38))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r312 F Input Zero Weights H N Top Y B X j).

Definition sem_r330 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*30))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r314 F Input Zero Weights H N Top Y B X j).

Definition sem_r332 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*39))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r316 F Input Zero Weights H N Top Y B X j).

Definition sem_r334 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*31))) (sem_r212 F Input Zero Weights H N Top Y B X j) (sem_r318 F Input Zero Weights H N Top Y B X j).

Definition sem_r336 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 0 0 j.

Definition sem_r338 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 0 1 j.

Definition sem_r340 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 0 2 j.

Definition sem_r342 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*48))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r320 F Input Zero Weights H N Top Y B X j).

Definition sem_r344 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*40))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r322 F Input Zero Weights H N Top Y B X j).

Definition sem_r346 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*49))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r324 F Input Zero Weights H N Top Y B X j).

Definition sem_r348 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*41))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r326 F Input Zero Weights H N Top Y B X j).

Definition sem_r350 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*50))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r328 F Input Zero Weights H N Top Y B X j).

Definition sem_r352 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*42))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r330 F Input Zero Weights H N Top Y B X j).

Definition sem_r354 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*51))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r332 F Input Zero Weights H N Top Y B X j).

Definition sem_r356 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*43))) (sem_r238 F Input Zero Weights H N Top Y B X j) (sem_r334 F Input Zero Weights H N Top Y B X j).

Definition sem_r358 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*60))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r342 F Input Zero Weights H N Top Y B X j).

Definition sem_r360 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*52))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r344 F Input Zero Weights H N Top Y B X j).

Definition sem_r362 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*61))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r346 F Input Zero Weights H N Top Y B X j).

Definition sem_r364 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*53))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r348 F Input Zero Weights H N Top Y B X j).

Definition sem_r366 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*62))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r350 F Input Zero Weights H N Top Y B X j).

Definition sem_r368 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*54))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r352 F Input Zero Weights H N Top Y B X j).

Definition sem_r370 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*63))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r354 F Input Zero Weights H N Top Y B X j).

Definition sem_r372 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*55))) (sem_r240 F Input Zero Weights H N Top Y B X j) (sem_r356 F Input Zero Weights H N Top Y B X j).

Definition sem_r374 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*72))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r358 F Input Zero Weights H N Top Y B X j).

Definition sem_r376 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*64))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r360 F Input Zero Weights H N Top Y B X j).

Definition sem_r378 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*73))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r362 F Input Zero Weights H N Top Y B X j).

Definition sem_r380 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*65))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r364 F Input Zero Weights H N Top Y B X j).

Definition sem_r382 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*74))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r366 F Input Zero Weights H N Top Y B X j).

Definition sem_r384 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*66))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r368 F Input Zero Weights H N Top Y B X j).

Definition sem_r386 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*75))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r370 F Input Zero Weights H N Top Y B X j).

Definition sem_r388 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*67))) (sem_r242 F Input Zero Weights H N Top Y B X j) (sem_r372 F Input Zero Weights H N Top Y B X j).

Definition sem_r390 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 1 0 j.

Definition sem_r392 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 1 1 j.

Definition sem_r394 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 1 2 j.

Definition sem_r396 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*84))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r374 F Input Zero Weights H N Top Y B X j).

Definition sem_r398 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*76))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r376 F Input Zero Weights H N Top Y B X j).

Definition sem_r400 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*85))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r378 F Input Zero Weights H N Top Y B X j).

Definition sem_r402 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*77))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r380 F Input Zero Weights H N Top Y B X j).

Definition sem_r404 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*86))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r382 F Input Zero Weights H N Top Y B X j).

Definition sem_r406 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*78))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r384 F Input Zero Weights H N Top Y B X j).

Definition sem_r408 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*87))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r386 F Input Zero Weights H N Top Y B X j).

Definition sem_r410 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*79))) (sem_r262 F Input Zero Weights H N Top Y B X j) (sem_r388 F Input Zero Weights H N Top Y B X j).

Definition sem_r412 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*96))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r396 F Input Zero Weights H N Top Y B X j).

Definition sem_r414 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*88))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r398 F Input Zero Weights H N Top Y B X j).

Definition sem_r416 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*97))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r400 F Input Zero Weights H N Top Y B X j).

Definition sem_r418 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*89))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r402 F Input Zero Weights H N Top Y B X j).

Definition sem_r420 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*98))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r404 F Input Zero Weights H N Top Y B X j).

Definition sem_r422 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*90))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r406 F Input Zero Weights H N Top Y B X j).

Definition sem_r424 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*99))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r408 F Input Zero Weights H N Top Y B X j).

Definition sem_r426 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*91))) (sem_r266 F Input Zero Weights H N Top Y B X j) (sem_r410 F Input Zero Weights H N Top Y B X j).

Definition sem_r428 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+3))X 2 0 j.

Definition sem_r430 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 2 0 j.

Definition sem_r432 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+3))X 2 1 j.

Definition sem_r434 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 2 1 j.

Definition sem_r436 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+3))X 2 2 j.

Definition sem_r438 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+3))N X 2 2 j.

Definition sem_r440 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*108))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r412 F Input Zero Weights H N Top Y B X j).

Definition sem_r442 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*100))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r414 F Input Zero Weights H N Top Y B X j).

Definition sem_r444 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*109))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r416 F Input Zero Weights H N Top Y B X j).

Definition sem_r446 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*101))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r418 F Input Zero Weights H N Top Y B X j).

Definition sem_r448 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*110))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r420 F Input Zero Weights H N Top Y B X j).

Definition sem_r450 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*102))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r422 F Input Zero Weights H N Top Y B X j).

Definition sem_r452 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*111))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r424 F Input Zero Weights H N Top Y B X j).

Definition sem_r454 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*103))) (sem_r270 F Input Zero Weights H N Top Y B X j) (sem_r426 F Input Zero Weights H N Top Y B X j).

Definition sem_r458 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+4)) X 0 0 j.

Definition sem_r459 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+4)) X 0 1 j.

Definition sem_r460 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+4)) X 0 2 j.

Definition sem_r461 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+4)) X 1 0 j.

Definition sem_r462 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+4)) X 1 1 j.

Definition sem_r463 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F (row_base Input Zero H N (2*Y-Top+4)) X 1 2 j.

Definition sem_r464 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*8))) (sem_r336 F Input Zero Weights H N Top Y B X j) (sem_r442 F Input Zero Weights H N Top Y B X j).

Definition sem_r466 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*9))) (sem_r336 F Input Zero Weights H N Top Y B X j) (sem_r446 F Input Zero Weights H N Top Y B X j).

Definition sem_r468 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*10))) (sem_r336 F Input Zero Weights H N Top Y B X j) (sem_r450 F Input Zero Weights H N Top Y B X j).

Definition sem_r470 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*11))) (sem_r336 F Input Zero Weights H N Top Y B X j) (sem_r454 F Input Zero Weights H N Top Y B X j).

Definition sem_r472 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*20))) (sem_r338 F Input Zero Weights H N Top Y B X j) (sem_r464 F Input Zero Weights H N Top Y B X j).

Definition sem_r474 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*21))) (sem_r338 F Input Zero Weights H N Top Y B X j) (sem_r466 F Input Zero Weights H N Top Y B X j).

Definition sem_r476 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*22))) (sem_r338 F Input Zero Weights H N Top Y B X j) (sem_r468 F Input Zero Weights H N Top Y B X j).

Definition sem_r478 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*23))) (sem_r338 F Input Zero Weights H N Top Y B X j) (sem_r470 F Input Zero Weights H N Top Y B X j).

Definition sem_r480 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*32))) (sem_r340 F Input Zero Weights H N Top Y B X j) (sem_r472 F Input Zero Weights H N Top Y B X j).

Definition sem_r482 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*33))) (sem_r340 F Input Zero Weights H N Top Y B X j) (sem_r474 F Input Zero Weights H N Top Y B X j).

Definition sem_r484 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*34))) (sem_r340 F Input Zero Weights H N Top Y B X j) (sem_r476 F Input Zero Weights H N Top Y B X j).

Definition sem_r486 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*35))) (sem_r340 F Input Zero Weights H N Top Y B X j) (sem_r478 F Input Zero Weights H N Top Y B X j).

Definition sem_r488 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 0 0 j.

Definition sem_r490 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 0 1 j.

Definition sem_r492 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 0 2 j.

Definition sem_r494 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*44))) (sem_r390 F Input Zero Weights H N Top Y B X j) (sem_r480 F Input Zero Weights H N Top Y B X j).

Definition sem_r496 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*45))) (sem_r390 F Input Zero Weights H N Top Y B X j) (sem_r482 F Input Zero Weights H N Top Y B X j).

Definition sem_r498 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*46))) (sem_r390 F Input Zero Weights H N Top Y B X j) (sem_r484 F Input Zero Weights H N Top Y B X j).

Definition sem_r500 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*47))) (sem_r390 F Input Zero Weights H N Top Y B X j) (sem_r486 F Input Zero Weights H N Top Y B X j).

Definition sem_r502 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*56))) (sem_r392 F Input Zero Weights H N Top Y B X j) (sem_r494 F Input Zero Weights H N Top Y B X j).

Definition sem_r504 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*57))) (sem_r392 F Input Zero Weights H N Top Y B X j) (sem_r496 F Input Zero Weights H N Top Y B X j).

Definition sem_r506 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*58))) (sem_r392 F Input Zero Weights H N Top Y B X j) (sem_r498 F Input Zero Weights H N Top Y B X j).

Definition sem_r508 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*59))) (sem_r392 F Input Zero Weights H N Top Y B X j) (sem_r500 F Input Zero Weights H N Top Y B X j).

Definition sem_r510 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*68))) (sem_r394 F Input Zero Weights H N Top Y B X j) (sem_r502 F Input Zero Weights H N Top Y B X j).

Definition sem_r512 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*69))) (sem_r394 F Input Zero Weights H N Top Y B X j) (sem_r504 F Input Zero Weights H N Top Y B X j).

Definition sem_r514 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*70))) (sem_r394 F Input Zero Weights H N Top Y B X j) (sem_r506 F Input Zero Weights H N Top Y B X j).

Definition sem_r516 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*71))) (sem_r394 F Input Zero Weights H N Top Y B X j) (sem_r508 F Input Zero Weights H N Top Y B X j).

Definition sem_r518 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 1 0 j.

Definition sem_r520 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 1 1 j.

Definition sem_r522 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 1 2 j.

Definition sem_r524 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*80))) (sem_r430 F Input Zero Weights H N Top Y B X j) (sem_r510 F Input Zero Weights H N Top Y B X j).

Definition sem_r526 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*81))) (sem_r430 F Input Zero Weights H N Top Y B X j) (sem_r512 F Input Zero Weights H N Top Y B X j).

Definition sem_r528 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*82))) (sem_r430 F Input Zero Weights H N Top Y B X j) (sem_r514 F Input Zero Weights H N Top Y B X j).

Definition sem_r530 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*83))) (sem_r430 F Input Zero Weights H N Top Y B X j) (sem_r516 F Input Zero Weights H N Top Y B X j).

Definition sem_r532 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*92))) (sem_r434 F Input Zero Weights H N Top Y B X j) (sem_r524 F Input Zero Weights H N Top Y B X j).

Definition sem_r534 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*93))) (sem_r434 F Input Zero Weights H N Top Y B X j) (sem_r526 F Input Zero Weights H N Top Y B X j).

Definition sem_r536 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*94))) (sem_r434 F Input Zero Weights H N Top Y B X j) (sem_r528 F Input Zero Weights H N Top Y B X j).

Definition sem_r538 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*95))) (sem_r434 F Input Zero Weights H N Top Y B X j) (sem_r530 F Input Zero Weights H N Top Y B X j).

Definition sem_r540 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+4))X 2 0 j.

Definition sem_r542 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 2 0 j.

Definition sem_r544 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+4))X 2 1 j.

Definition sem_r546 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 2 1 j.

Definition sem_r548 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=input_column F(row_base Input Zero H N(2*Y-Top+4))X 2 2 j.

Definition sem_r550 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=masked_column F(row_base Input Zero H N(2*Y-Top+4))N X 2 2 j.

Definition sem_r552 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*104))) (sem_r438 F Input Zero Weights H N Top Y B X j) (sem_r532 F Input Zero Weights H N Top Y B X j).

Definition sem_r554 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*105))) (sem_r438 F Input Zero Weights H N Top Y B X j) (sem_r534 F Input Zero Weights H N Top Y B X j).

Definition sem_r556 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*106))) (sem_r438 F Input Zero Weights H N Top Y B X j) (sem_r536 F Input Zero Weights H N Top Y B X j).

Definition sem_r558 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*107))) (sem_r438 F Input Zero Weights H N Top Y B X j) (sem_r538 F Input Zero Weights H N Top Y B X j).

Definition sem_r560 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*12))) (sem_r488 F Input Zero Weights H N Top Y B X j) (sem_r552 F Input Zero Weights H N Top Y B X j).

Definition sem_r562 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*13))) (sem_r488 F Input Zero Weights H N Top Y B X j) (sem_r554 F Input Zero Weights H N Top Y B X j).

Definition sem_r564 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*14))) (sem_r488 F Input Zero Weights H N Top Y B X j) (sem_r556 F Input Zero Weights H N Top Y B X j).

Definition sem_r566 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*15))) (sem_r488 F Input Zero Weights H N Top Y B X j) (sem_r558 F Input Zero Weights H N Top Y B X j).

Definition sem_r568 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*24))) (sem_r490 F Input Zero Weights H N Top Y B X j) (sem_r560 F Input Zero Weights H N Top Y B X j).

Definition sem_r570 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*25))) (sem_r490 F Input Zero Weights H N Top Y B X j) (sem_r562 F Input Zero Weights H N Top Y B X j).

Definition sem_r572 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*26))) (sem_r490 F Input Zero Weights H N Top Y B X j) (sem_r564 F Input Zero Weights H N Top Y B X j).

Definition sem_r574 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*27))) (sem_r490 F Input Zero Weights H N Top Y B X j) (sem_r566 F Input Zero Weights H N Top Y B X j).

Definition sem_r576 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*36))) (sem_r492 F Input Zero Weights H N Top Y B X j) (sem_r568 F Input Zero Weights H N Top Y B X j).

Definition sem_r578 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*37))) (sem_r492 F Input Zero Weights H N Top Y B X j) (sem_r570 F Input Zero Weights H N Top Y B X j).

Definition sem_r580 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*38))) (sem_r492 F Input Zero Weights H N Top Y B X j) (sem_r572 F Input Zero Weights H N Top Y B X j).

Definition sem_r582 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*39))) (sem_r492 F Input Zero Weights H N Top Y B X j) (sem_r574 F Input Zero Weights H N Top Y B X j).

Definition sem_r584 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*48))) (sem_r518 F Input Zero Weights H N Top Y B X j) (sem_r576 F Input Zero Weights H N Top Y B X j).

Definition sem_r586 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*49))) (sem_r518 F Input Zero Weights H N Top Y B X j) (sem_r578 F Input Zero Weights H N Top Y B X j).

Definition sem_r588 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*50))) (sem_r518 F Input Zero Weights H N Top Y B X j) (sem_r580 F Input Zero Weights H N Top Y B X j).

Definition sem_r590 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*51))) (sem_r518 F Input Zero Weights H N Top Y B X j) (sem_r582 F Input Zero Weights H N Top Y B X j).

Definition sem_r592 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*60))) (sem_r520 F Input Zero Weights H N Top Y B X j) (sem_r584 F Input Zero Weights H N Top Y B X j).

Definition sem_r594 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*61))) (sem_r520 F Input Zero Weights H N Top Y B X j) (sem_r586 F Input Zero Weights H N Top Y B X j).

Definition sem_r596 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*62))) (sem_r520 F Input Zero Weights H N Top Y B X j) (sem_r588 F Input Zero Weights H N Top Y B X j).

Definition sem_r598 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*63))) (sem_r520 F Input Zero Weights H N Top Y B X j) (sem_r590 F Input Zero Weights H N Top Y B X j).

Definition sem_r600 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*72))) (sem_r522 F Input Zero Weights H N Top Y B X j) (sem_r592 F Input Zero Weights H N Top Y B X j).

Definition sem_r602 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*73))) (sem_r522 F Input Zero Weights H N Top Y B X j) (sem_r594 F Input Zero Weights H N Top Y B X j).

Definition sem_r604 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*74))) (sem_r522 F Input Zero Weights H N Top Y B X j) (sem_r596 F Input Zero Weights H N Top Y B X j).

Definition sem_r606 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*75))) (sem_r522 F Input Zero Weights H N Top Y B X j) (sem_r598 F Input Zero Weights H N Top Y B X j).

Definition sem_r608 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*84))) (sem_r542 F Input Zero Weights H N Top Y B X j) (sem_r600 F Input Zero Weights H N Top Y B X j).

Definition sem_r610 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*85))) (sem_r542 F Input Zero Weights H N Top Y B X j) (sem_r602 F Input Zero Weights H N Top Y B X j).

Definition sem_r612 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*86))) (sem_r542 F Input Zero Weights H N Top Y B X j) (sem_r604 F Input Zero Weights H N Top Y B X j).

Definition sem_r614 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*87))) (sem_r542 F Input Zero Weights H N Top Y B X j) (sem_r606 F Input Zero Weights H N Top Y B X j).

Definition sem_r616 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*96))) (sem_r546 F Input Zero Weights H N Top Y B X j) (sem_r608 F Input Zero Weights H N Top Y B X j).

Definition sem_r618 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*97))) (sem_r546 F Input Zero Weights H N Top Y B X j) (sem_r610 F Input Zero Weights H N Top Y B X j).

Definition sem_r620 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*98))) (sem_r546 F Input Zero Weights H N Top Y B X j) (sem_r612 F Input Zero Weights H N Top Y B X j).

Definition sem_r622 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*99))) (sem_r546 F Input Zero Weights H N Top Y B X j) (sem_r614 F Input Zero Weights H N Top Y B X j).

Definition sem_r624 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*108))) (sem_r550 F Input Zero Weights H N Top Y B X j) (sem_r616 F Input Zero Weights H N Top Y B X j).

Definition sem_r626 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*109))) (sem_r550 F Input Zero Weights H N Top Y B X j) (sem_r618 F Input Zero Weights H N Top Y B X j).

Definition sem_r628 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*110))) (sem_r550 F Input Zero Weights H N Top Y B X j) (sem_r620 F Input Zero Weights H N Top Y B X j).

Definition sem_r630 (F:ROMap)(Input Zero Weights H N Top Y B X:Z)(j:Z):Z:=rv_ffma (bits32(get F (Weights+448*B+4*111))) (sem_r550 F Input Zero Weights H N Top Y B X j) (sem_r622 F Input Zero Weights H N Top Y B X j).

Lemma lift_b_merge_4 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r80 r82 r84 r86 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_4 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r80 r82 r84 r86 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r80 (sem_r80 F Input Zero Weights H N Top Y B X) /\
active_eq VL r82 (sem_r82 F Input Zero Weights H N Top Y B X) /\
active_eq VL r84 (sem_r84 F Input Zero Weights H N Top Y B X) /\
active_eq VL r86 (sem_r86 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r80 r82 r84 r86 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_4 in HIST.
destruct HIST as[t1 HIST].
destruct HIST as[r2 HIST].
destruct HIST as[t3 HIST].
destruct HIST as[r4 HIST].
destruct HIST as[t5 HIST].
destruct HIST as[r6 HIST].
destruct HIST as[t7 HIST].
destruct HIST as[r8 HIST].
destruct HIST as[t9 HIST].
destruct HIST as[t11 HIST].
destruct HIST as[t13 HIST].
destruct HIST as[t15 HIST].
destruct HIST as[t17 HIST].
destruct HIST as[t19 HIST].
destruct HIST as[t21 HIST].
destruct HIST as[t23 HIST].
destruct HIST as[t25 HIST].
destruct HIST as[t27 HIST].
destruct HIST as[t29 HIST].
destruct HIST as[t31 HIST].
destruct HIST as[t33 HIST].
destruct HIST as[t35 HIST].
destruct HIST as[t37 HIST].
destruct HIST as[t39 HIST].
destruct HIST as[r40 HIST].
destruct HIST as[t41 HIST].
destruct HIST as[r42 HIST].
destruct HIST as[r43 HIST].
destruct HIST as[r44 HIST].
destruct HIST as[r45 HIST].
destruct HIST as[r46 HIST].
destruct HIST as[r47 HIST].
destruct HIST as[t49 HIST].
destruct HIST as[t51 HIST].
destruct HIST as[t53 HIST].
destruct HIST as[t55 HIST].
destruct HIST as[t57 HIST].
destruct HIST as[t59 HIST].
destruct HIST as[t61 HIST].
destruct HIST as[t63 HIST].
destruct HIST as[t65 HIST].
destruct HIST as[t67 HIST].
destruct HIST as[t69 HIST].
destruct HIST as[t71 HIST].
destruct HIST as[t73 HIST].
destruct HIST as[t81 HIST].
destruct HIST as[t83 HIST].
destruct HIST as[t85 HIST].
destruct HIST as[t87 HIST].
destruct HIST as [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 [HC19 [HC20 [HC21 [HC22 [HC23 [HC24 [HC25 [HC26 [HC27 [HC28 [HC29 [HC30 [HC31 [HC32 [HC33 [HC34 [HC35 [HC36 [HC37 [HC38 [HC39 [HC40 [HC41 [HC42 [HC43 [HC44 [HC45 [HC46 [HC47 [HC48 [HC49 [HC50 [HC51 [HC52 [HC53 [HC54 [HC55 [HC56 [HC57 [HC58 [HC59 [HC60 [HC61 [HC62 [HC63 [HC64 [HC65 [HC66 [HC67 [HC68 [HC69 [HC70 [HC71 [HC72 [HC73 [HC74 [HC75 [HC76 [HC77 [HC78 [HC79 [HC80 [HC81 [HC82 [HC83 [HC84 [HC85 [HC86 HC87]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r0:active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X))by(unfold sem_r0;rewrite HC1;apply active_move).
assert(A_r2:active_eq VL r2 (sem_r2 F Input Zero Weights H N Top Y B X))by(unfold sem_r2;rewrite HC3;apply active_move).
assert(A_r4:active_eq VL r4 (sem_r4 F Input Zero Weights H N Top Y B X))by(unfold sem_r4;rewrite HC5;apply active_move).
assert(A_r6:active_eq VL r6 (sem_r6 F Input Zero Weights H N Top Y B X))by(unfold sem_r6;rewrite HC7;apply active_move).
assert(A_r8:active_eq VL r8 (sem_r8 F Input Zero Weights H N Top Y B X))by(unfold sem_r8;rewrite HC9;apply active_move).
assert(A_r10:active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X))by(unfold sem_r10;rewrite HC11;apply active_move).
assert(A_r12:active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X))by(unfold sem_r12;rewrite HC13;apply active_move).
assert(A_r14:active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X))by(unfold sem_r14;rewrite HC15;apply active_move).
assert(A_r16:active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X))by(unfold sem_r16;rewrite HC17;apply active_move).
assert(A_r18:active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X))by(unfold sem_r18;rewrite HC19;eapply active_sge;exact A_IX).
assert(A_r20:active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X))by(unfold sem_r20;rewrite HC21;eapply active_slt;exact A_IX).
assert(A_r22:active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X))by(unfold sem_r22;rewrite HC23;apply active_mask_pair;[exact A_r18|exact A_r20]).
assert(A_r24:active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X))by(unfold sem_r24;rewrite HC25;apply active_index_add;exact HI).
assert(A_r26:active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X))by(unfold sem_r26;rewrite HC27;eapply active_sge;exact A_r24).
assert(A_r28:active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X))by(unfold sem_r28;rewrite HC29;eapply active_slt;exact A_r24).
assert(A_r30:active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X))by(unfold sem_r30;rewrite HC31;apply active_mask_pair;[exact A_r26|exact A_r28]).
assert(A_r32:active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X))by(unfold sem_r32;rewrite HC33;apply active_index_add;exact HI).
assert(A_r34:active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X))by(unfold sem_r34;rewrite HC35;eapply active_sge;exact A_r32).
assert(A_r36:active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X))by(unfold sem_r36;rewrite HC37;eapply active_slt;exact A_r32).
assert(A_r38:active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X))by(unfold sem_r38;rewrite HC39;apply active_mask_pair;[exact A_r34|exact A_r36]).
assert(A_r42:active_eq VL r42 (sem_r42 F Input Zero Weights H N Top Y B X))by(unfold sem_r42;rewrite HC42, HC41;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+0)) N X t41 0 0);try assumption;lia).
assert(A_r43:active_eq VL r43 (sem_r43 F Input Zero Weights H N Top Y B X))by(unfold sem_r43;rewrite HC43, HC41;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+0)) N X t41 0 1);try assumption;lia).
assert(A_r44:active_eq VL r44 (sem_r44 F Input Zero Weights H N Top Y B X))by(unfold sem_r44;rewrite HC44, HC41;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+0)) N X t41 0 2);try assumption;lia).
assert(A_r45:active_eq VL r45 (sem_r45 F Input Zero Weights H N Top Y B X))by(unfold sem_r45;rewrite HC45, HC41;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+0)) N X t41 1 0);try assumption;lia).
assert(A_r46:active_eq VL r46 (sem_r46 F Input Zero Weights H N Top Y B X))by(unfold sem_r46;rewrite HC46, HC41;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+0)) N X t41 1 1);try assumption;lia).
assert(A_r47:active_eq VL r47 (sem_r47 F Input Zero Weights H N Top Y B X))by(unfold sem_r47;rewrite HC47, HC41;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+0)) N X t41 1 2);try assumption;lia).
assert(A_r48:active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X))by(unfold sem_r48;rewrite HC49;apply merge_column;[exact A_r0|exact A_r42|exact A_r22]).
assert(A_r50:active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X))by(unfold sem_r50;rewrite HC51;apply merge_column;[exact A_r0|exact A_r43|exact A_r22]).
assert(A_r52:active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X))by(unfold sem_r52;rewrite HC53;apply merge_column;[exact A_r0|exact A_r44|exact A_r22]).
assert(A_r54:active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X))by(unfold sem_r54;rewrite HC55;apply merge_column;[exact A_r0|exact A_r45|exact A_r30]).
assert(A_r56:active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X))by(unfold sem_r56;rewrite HC57;apply merge_column;[exact A_r0|exact A_r46|exact A_r30]).
assert(A_r58:active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X))by(unfold sem_r58;rewrite HC59;apply merge_column;[exact A_r0|exact A_r47|exact A_r30]).
assert(A_r60:active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X))by(unfold sem_r60;rewrite HC61;apply slide_column;[lia|exact A_r42|unfold input_column;f_equal;f_equal;ring]).
assert(A_r62:active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X))by(unfold sem_r62;rewrite HC63;apply merge_column;[exact A_r0|exact A_r60|exact A_r38]).
assert(A_r64:active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X))by(unfold sem_r64;rewrite HC65;apply slide_column;[lia|exact A_r43|unfold input_column;f_equal;f_equal;ring]).
assert(A_r66:active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X))by(unfold sem_r66;rewrite HC67;apply merge_column;[exact A_r0|exact A_r64|exact A_r38]).
assert(A_r68:active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X))by(unfold sem_r68;rewrite HC69;apply slide_column;[lia|exact A_r44|unfold input_column;f_equal;f_equal;ring]).
assert(A_r70:active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X))by(unfold sem_r70;rewrite HC71;apply merge_column;[exact A_r0|exact A_r68|exact A_r38]).
assert(A_r74:active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X))by(unfold sem_r74;rewrite HC74, HC73;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+1)) N X t73 0 0);try assumption;lia).
assert(A_r75:active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X))by(unfold sem_r75;rewrite HC75, HC73;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+1)) N X t73 0 1);try assumption;lia).
assert(A_r76:active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X))by(unfold sem_r76;rewrite HC76, HC73;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+1)) N X t73 0 2);try assumption;lia).
assert(A_r77:active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X))by(unfold sem_r77;rewrite HC77, HC73;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+1)) N X t73 1 0);try assumption;lia).
assert(A_r78:active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X))by(unfold sem_r78;rewrite HC78, HC73;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+1)) N X t73 1 1);try assumption;lia).
assert(A_r79:active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X))by(unfold sem_r79;rewrite HC79, HC73;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+1)) N X t73 1 2);try assumption;lia).
assert(A_r80:active_eq VL r80 (sem_r80 F Input Zero Weights H N Top Y B X))by(unfold sem_r80;rewrite HC81;apply active_fma;[exact A_r2|exact A_r48]).
assert(A_r82:active_eq VL r82 (sem_r82 F Input Zero Weights H N Top Y B X))by(unfold sem_r82;rewrite HC83;apply active_fma;[exact A_r4|exact A_r48]).
assert(A_r84:active_eq VL r84 (sem_r84 F Input Zero Weights H N Top Y B X))by(unfold sem_r84;rewrite HC85;apply active_fma;[exact A_r6|exact A_r48]).
assert(A_r86:active_eq VL r86 (sem_r86 F Input Zero Weights H N Top Y B X))by(unfold sem_r86;rewrite HC87;apply active_fma;[exact A_r8|exact A_r48]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_8 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r88 r90 r92 r94 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_8 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r88 r90 r92 r94 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r88 (sem_r88 F Input Zero Weights H N Top Y B X) /\
active_eq VL r90 (sem_r90 F Input Zero Weights H N Top Y B X) /\
active_eq VL r92 (sem_r92 F Input Zero Weights H N Top Y B X) /\
active_eq VL r94 (sem_r94 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r88 r90 r92 r94 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_8 in HIST.
destruct HIST as[r80 HIST].
destruct HIST as[r82 HIST].
destruct HIST as[r84 HIST].
destruct HIST as[r86 HIST].
destruct HIST as[t89 HIST].
destruct HIST as[t91 HIST].
destruct HIST as[t93 HIST].
destruct HIST as[t95 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_4 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r80 r82 r84 r86 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r80 [A_r82 [A_r84 [A_r86 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r88:active_eq VL r88 (sem_r88 F Input Zero Weights H N Top Y B X))by(unfold sem_r88;rewrite HC1;apply active_fma;[exact A_r80|exact A_r50]).
assert(A_r90:active_eq VL r90 (sem_r90 F Input Zero Weights H N Top Y B X))by(unfold sem_r90;rewrite HC3;apply active_fma;[exact A_r82|exact A_r50]).
assert(A_r92:active_eq VL r92 (sem_r92 F Input Zero Weights H N Top Y B X))by(unfold sem_r92;rewrite HC5;apply active_fma;[exact A_r84|exact A_r50]).
assert(A_r94:active_eq VL r94 (sem_r94 F Input Zero Weights H N Top Y B X))by(unfold sem_r94;rewrite HC7;apply active_fma;[exact A_r86|exact A_r50]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_12 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r96 r98 r100 r102 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_12 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r96 r98 r100 r102 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r96 (sem_r96 F Input Zero Weights H N Top Y B X) /\
active_eq VL r98 (sem_r98 F Input Zero Weights H N Top Y B X) /\
active_eq VL r100 (sem_r100 F Input Zero Weights H N Top Y B X) /\
active_eq VL r102 (sem_r102 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r96 r98 r100 r102 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_12 in HIST.
destruct HIST as[r88 HIST].
destruct HIST as[r90 HIST].
destruct HIST as[r92 HIST].
destruct HIST as[r94 HIST].
destruct HIST as[t97 HIST].
destruct HIST as[t99 HIST].
destruct HIST as[t101 HIST].
destruct HIST as[t103 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_8 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r88 r90 r92 r94 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r88 [A_r90 [A_r92 [A_r94 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r96:active_eq VL r96 (sem_r96 F Input Zero Weights H N Top Y B X))by(unfold sem_r96;rewrite HC1;apply active_fma;[exact A_r88|exact A_r52]).
assert(A_r98:active_eq VL r98 (sem_r98 F Input Zero Weights H N Top Y B X))by(unfold sem_r98;rewrite HC3;apply active_fma;[exact A_r90|exact A_r52]).
assert(A_r100:active_eq VL r100 (sem_r100 F Input Zero Weights H N Top Y B X))by(unfold sem_r100;rewrite HC5;apply active_fma;[exact A_r92|exact A_r52]).
assert(A_r102:active_eq VL r102 (sem_r102 F Input Zero Weights H N Top Y B X))by(unfold sem_r102;rewrite HC7;apply active_fma;[exact A_r94|exact A_r52]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_16 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r110 r112 r114 r116 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_16 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r110 r112 r114 r116 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r110 (sem_r110 F Input Zero Weights H N Top Y B X) /\
active_eq VL r112 (sem_r112 F Input Zero Weights H N Top Y B X) /\
active_eq VL r114 (sem_r114 F Input Zero Weights H N Top Y B X) /\
active_eq VL r116 (sem_r116 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r110 r112 r114 r116 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_16 in HIST.
destruct HIST as[r96 HIST].
destruct HIST as[r98 HIST].
destruct HIST as[r100 HIST].
destruct HIST as[r102 HIST].
destruct HIST as[t105 HIST].
destruct HIST as[t107 HIST].
destruct HIST as[t109 HIST].
destruct HIST as[t111 HIST].
destruct HIST as[t113 HIST].
destruct HIST as[t115 HIST].
destruct HIST as[t117 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 HC13]]]]]]]]]]]]]].
pose proof(lift_b_merge_12 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r96 r98 r100 r102 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r96 [A_r98 [A_r100 [A_r102 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r104:active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X))by(unfold sem_r104;rewrite HC1;apply merge_column;[exact A_r0|exact A_r74|exact A_r22]).
assert(A_r106:active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X))by(unfold sem_r106;rewrite HC3;apply merge_column;[exact A_r0|exact A_r75|exact A_r22]).
assert(A_r108:active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X))by(unfold sem_r108;rewrite HC5;apply merge_column;[exact A_r0|exact A_r76|exact A_r22]).
assert(A_r110:active_eq VL r110 (sem_r110 F Input Zero Weights H N Top Y B X))by(unfold sem_r110;rewrite HC7;apply active_fma;[exact A_r96|exact A_r54]).
assert(A_r112:active_eq VL r112 (sem_r112 F Input Zero Weights H N Top Y B X))by(unfold sem_r112;rewrite HC9;apply active_fma;[exact A_r98|exact A_r54]).
assert(A_r114:active_eq VL r114 (sem_r114 F Input Zero Weights H N Top Y B X))by(unfold sem_r114;rewrite HC11;apply active_fma;[exact A_r100|exact A_r54]).
assert(A_r116:active_eq VL r116 (sem_r116 F Input Zero Weights H N Top Y B X))by(unfold sem_r116;rewrite HC13;apply active_fma;[exact A_r102|exact A_r54]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_20 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r118 r120 r122 r124 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_20 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r118 r120 r122 r124 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r118 (sem_r118 F Input Zero Weights H N Top Y B X) /\
active_eq VL r120 (sem_r120 F Input Zero Weights H N Top Y B X) /\
active_eq VL r122 (sem_r122 F Input Zero Weights H N Top Y B X) /\
active_eq VL r124 (sem_r124 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r118 r120 r122 r124 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_20 in HIST.
destruct HIST as[r110 HIST].
destruct HIST as[r112 HIST].
destruct HIST as[r114 HIST].
destruct HIST as[r116 HIST].
destruct HIST as[t119 HIST].
destruct HIST as[t121 HIST].
destruct HIST as[t123 HIST].
destruct HIST as[t125 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_16 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r110 r112 r114 r116 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r110 [A_r112 [A_r114 [A_r116 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r118:active_eq VL r118 (sem_r118 F Input Zero Weights H N Top Y B X))by(unfold sem_r118;rewrite HC1;apply active_fma;[exact A_r110|exact A_r56]).
assert(A_r120:active_eq VL r120 (sem_r120 F Input Zero Weights H N Top Y B X))by(unfold sem_r120;rewrite HC3;apply active_fma;[exact A_r112|exact A_r56]).
assert(A_r122:active_eq VL r122 (sem_r122 F Input Zero Weights H N Top Y B X))by(unfold sem_r122;rewrite HC5;apply active_fma;[exact A_r114|exact A_r56]).
assert(A_r124:active_eq VL r124 (sem_r124 F Input Zero Weights H N Top Y B X))by(unfold sem_r124;rewrite HC7;apply active_fma;[exact A_r116|exact A_r56]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_24 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r126 r128 r130 r132 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_24 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r126 r128 r130 r132 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r126 (sem_r126 F Input Zero Weights H N Top Y B X) /\
active_eq VL r128 (sem_r128 F Input Zero Weights H N Top Y B X) /\
active_eq VL r130 (sem_r130 F Input Zero Weights H N Top Y B X) /\
active_eq VL r132 (sem_r132 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r126 r128 r130 r132 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_24 in HIST.
destruct HIST as[r118 HIST].
destruct HIST as[r120 HIST].
destruct HIST as[r122 HIST].
destruct HIST as[r124 HIST].
destruct HIST as[t127 HIST].
destruct HIST as[t129 HIST].
destruct HIST as[t131 HIST].
destruct HIST as[t133 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_20 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r118 r120 r122 r124 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r118 [A_r120 [A_r122 [A_r124 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r126:active_eq VL r126 (sem_r126 F Input Zero Weights H N Top Y B X))by(unfold sem_r126;rewrite HC1;apply active_fma;[exact A_r118|exact A_r58]).
assert(A_r128:active_eq VL r128 (sem_r128 F Input Zero Weights H N Top Y B X))by(unfold sem_r128;rewrite HC3;apply active_fma;[exact A_r120|exact A_r58]).
assert(A_r130:active_eq VL r130 (sem_r130 F Input Zero Weights H N Top Y B X))by(unfold sem_r130;rewrite HC5;apply active_fma;[exact A_r122|exact A_r58]).
assert(A_r132:active_eq VL r132 (sem_r132 F Input Zero Weights H N Top Y B X))by(unfold sem_r132;rewrite HC7;apply active_fma;[exact A_r124|exact A_r58]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_28 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r140 r142 r144 r146 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_28 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r140 r142 r144 r146 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r140 (sem_r140 F Input Zero Weights H N Top Y B X) /\
active_eq VL r142 (sem_r142 F Input Zero Weights H N Top Y B X) /\
active_eq VL r144 (sem_r144 F Input Zero Weights H N Top Y B X) /\
active_eq VL r146 (sem_r146 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r140 r142 r144 r146 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_28 in HIST.
destruct HIST as[r126 HIST].
destruct HIST as[r128 HIST].
destruct HIST as[r130 HIST].
destruct HIST as[r132 HIST].
destruct HIST as[t135 HIST].
destruct HIST as[t137 HIST].
destruct HIST as[t139 HIST].
destruct HIST as[t141 HIST].
destruct HIST as[t143 HIST].
destruct HIST as[t145 HIST].
destruct HIST as[t147 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 HC13]]]]]]]]]]]]]].
pose proof(lift_b_merge_24 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r126 r128 r130 r132 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r126 [A_r128 [A_r130 [A_r132 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r134:active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X))by(unfold sem_r134;rewrite HC1;apply merge_column;[exact A_r0|exact A_r77|exact A_r30]).
assert(A_r136:active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X))by(unfold sem_r136;rewrite HC3;apply merge_column;[exact A_r0|exact A_r78|exact A_r30]).
assert(A_r138:active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X))by(unfold sem_r138;rewrite HC5;apply merge_column;[exact A_r0|exact A_r79|exact A_r30]).
assert(A_r140:active_eq VL r140 (sem_r140 F Input Zero Weights H N Top Y B X))by(unfold sem_r140;rewrite HC7;apply active_fma;[exact A_r126|exact A_r62]).
assert(A_r142:active_eq VL r142 (sem_r142 F Input Zero Weights H N Top Y B X))by(unfold sem_r142;rewrite HC9;apply active_fma;[exact A_r128|exact A_r62]).
assert(A_r144:active_eq VL r144 (sem_r144 F Input Zero Weights H N Top Y B X))by(unfold sem_r144;rewrite HC11;apply active_fma;[exact A_r130|exact A_r62]).
assert(A_r146:active_eq VL r146 (sem_r146 F Input Zero Weights H N Top Y B X))by(unfold sem_r146;rewrite HC13;apply active_fma;[exact A_r132|exact A_r62]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_32 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r148 r150 r152 r154 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_32 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r148 r150 r152 r154 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r148 (sem_r148 F Input Zero Weights H N Top Y B X) /\
active_eq VL r150 (sem_r150 F Input Zero Weights H N Top Y B X) /\
active_eq VL r152 (sem_r152 F Input Zero Weights H N Top Y B X) /\
active_eq VL r154 (sem_r154 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r148 r150 r152 r154 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HIST.
unfold b_merge_32 in HIST.
destruct HIST as[r140 HIST].
destruct HIST as[r142 HIST].
destruct HIST as[r144 HIST].
destruct HIST as[r146 HIST].
destruct HIST as[t149 HIST].
destruct HIST as[t151 HIST].
destruct HIST as[t153 HIST].
destruct HIST as[t155 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_28 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r140 r142 r144 r146 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r140 [A_r142 [A_r144 [A_r146 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r148:active_eq VL r148 (sem_r148 F Input Zero Weights H N Top Y B X))by(unfold sem_r148;rewrite HC1;apply active_fma;[exact A_r140|exact A_r66]).
assert(A_r150:active_eq VL r150 (sem_r150 F Input Zero Weights H N Top Y B X))by(unfold sem_r150;rewrite HC3;apply active_fma;[exact A_r142|exact A_r66]).
assert(A_r152:active_eq VL r152 (sem_r152 F Input Zero Weights H N Top Y B X))by(unfold sem_r152;rewrite HC5;apply active_fma;[exact A_r144|exact A_r66]).
assert(A_r154:active_eq VL r154 (sem_r154 F Input Zero Weights H N Top Y B X))by(unfold sem_r154;rewrite HC7;apply active_fma;[exact A_r146|exact A_r66]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_36 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r168 r170 r172 r174 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_36 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r168 r170 r172 r174 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r168 (sem_r168 F Input Zero Weights H N Top Y B X) /\
active_eq VL r170 (sem_r170 F Input Zero Weights H N Top Y B X) /\
active_eq VL r172 (sem_r172 F Input Zero Weights H N Top Y B X) /\
active_eq VL r174 (sem_r174 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r74 (sem_r74 F Input Zero Weights H N Top Y B X) /\
active_eq VL r75 (sem_r75 F Input Zero Weights H N Top Y B X) /\
active_eq VL r76 (sem_r76 F Input Zero Weights H N Top Y B X) /\
active_eq VL r77 (sem_r77 F Input Zero Weights H N Top Y B X) /\
active_eq VL r78 (sem_r78 F Input Zero Weights H N Top Y B X) /\
active_eq VL r79 (sem_r79 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r168 r170 r172 r174 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_36 in HIST.
destruct HIST as[r148 HIST].
destruct HIST as[r150 HIST].
destruct HIST as[r152 HIST].
destruct HIST as[r154 HIST].
destruct HIST as[t157 HIST].
destruct HIST as[t159 HIST].
destruct HIST as[t161 HIST].
destruct HIST as[t163 HIST].
destruct HIST as[t165 HIST].
destruct HIST as[t167 HIST].
destruct HIST as[t169 HIST].
destruct HIST as[t171 HIST].
destruct HIST as[t173 HIST].
destruct HIST as[t175 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 HC19]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_32 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r148 r150 r152 r154 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r148 [A_r150 [A_r152 [A_r154 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 A_r68]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r156:active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X))by(unfold sem_r156;rewrite HC1;apply slide_column;[lia|exact A_r74|unfold input_column;f_equal;f_equal;ring]).
assert(A_r158:active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X))by(unfold sem_r158;rewrite HC3;apply merge_column;[exact A_r0|exact A_r156|exact A_r38]).
assert(A_r160:active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X))by(unfold sem_r160;rewrite HC5;apply slide_column;[lia|exact A_r75|unfold input_column;f_equal;f_equal;ring]).
assert(A_r162:active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X))by(unfold sem_r162;rewrite HC7;apply merge_column;[exact A_r0|exact A_r160|exact A_r38]).
assert(A_r164:active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X))by(unfold sem_r164;rewrite HC9;apply slide_column;[lia|exact A_r76|unfold input_column;f_equal;f_equal;ring]).
assert(A_r166:active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X))by(unfold sem_r166;rewrite HC11;apply merge_column;[exact A_r0|exact A_r164|exact A_r38]).
assert(A_r168:active_eq VL r168 (sem_r168 F Input Zero Weights H N Top Y B X))by(unfold sem_r168;rewrite HC13;apply active_fma;[exact A_r148|exact A_r70]).
assert(A_r170:active_eq VL r170 (sem_r170 F Input Zero Weights H N Top Y B X))by(unfold sem_r170;rewrite HC15;apply active_fma;[exact A_r150|exact A_r70]).
assert(A_r172:active_eq VL r172 (sem_r172 F Input Zero Weights H N Top Y B X))by(unfold sem_r172;rewrite HC17;apply active_fma;[exact A_r152|exact A_r70]).
assert(A_r174:active_eq VL r174 (sem_r174 F Input Zero Weights H N Top Y B X))by(unfold sem_r174;rewrite HC19;apply active_fma;[exact A_r154|exact A_r70]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_40 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r184 r186 r188 r190 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_40 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r184 r186 r188 r190 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r184 (sem_r184 F Input Zero Weights H N Top Y B X) /\
active_eq VL r186 (sem_r186 F Input Zero Weights H N Top Y B X) /\
active_eq VL r188 (sem_r188 F Input Zero Weights H N Top Y B X) /\
active_eq VL r190 (sem_r190 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r184 r186 r188 r190 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_40 in HIST.
destruct HIST as[r72 HIST].
destruct HIST as[r74 HIST].
destruct HIST as[r75 HIST].
destruct HIST as[r76 HIST].
destruct HIST as[r77 HIST].
destruct HIST as[r78 HIST].
destruct HIST as[r79 HIST].
destruct HIST as[r168 HIST].
destruct HIST as[r170 HIST].
destruct HIST as[r172 HIST].
destruct HIST as[r174 HIST].
destruct HIST as[t177 HIST].
destruct HIST as[t185 HIST].
destruct HIST as[t187 HIST].
destruct HIST as[t189 HIST].
destruct HIST as[t191 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_36 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r168 r170 r172 r174 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r168 [A_r170 [A_r172 [A_r174 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r74 [A_r75 [A_r76 [A_r77 [A_r78 [A_r79 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r178:active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X))by(unfold sem_r178;rewrite HC2, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+2)) N X t177 0 0);try assumption;lia).
assert(A_r179:active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X))by(unfold sem_r179;rewrite HC3, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+2)) N X t177 0 1);try assumption;lia).
assert(A_r180:active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X))by(unfold sem_r180;rewrite HC4, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+2)) N X t177 0 2);try assumption;lia).
assert(A_r181:active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X))by(unfold sem_r181;rewrite HC5, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+2)) N X t177 1 0);try assumption;lia).
assert(A_r182:active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X))by(unfold sem_r182;rewrite HC6, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+2)) N X t177 1 1);try assumption;lia).
assert(A_r183:active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X))by(unfold sem_r183;rewrite HC7, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+2)) N X t177 1 2);try assumption;lia).
assert(A_r184:active_eq VL r184 (sem_r184 F Input Zero Weights H N Top Y B X))by(unfold sem_r184;rewrite HC9;apply active_fma;[exact A_r168|exact A_r104]).
assert(A_r186:active_eq VL r186 (sem_r186 F Input Zero Weights H N Top Y B X))by(unfold sem_r186;rewrite HC11;apply active_fma;[exact A_r170|exact A_r104]).
assert(A_r188:active_eq VL r188 (sem_r188 F Input Zero Weights H N Top Y B X))by(unfold sem_r188;rewrite HC13;apply active_fma;[exact A_r172|exact A_r104]).
assert(A_r190:active_eq VL r190 (sem_r190 F Input Zero Weights H N Top Y B X))by(unfold sem_r190;rewrite HC15;apply active_fma;[exact A_r174|exact A_r104]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_44 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r192 r194 r196 r198 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_44 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r192 r194 r196 r198 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r192 (sem_r192 F Input Zero Weights H N Top Y B X) /\
active_eq VL r194 (sem_r194 F Input Zero Weights H N Top Y B X) /\
active_eq VL r196 (sem_r196 F Input Zero Weights H N Top Y B X) /\
active_eq VL r198 (sem_r198 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r192 r194 r196 r198 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_44 in HIST.
destruct HIST as[r184 HIST].
destruct HIST as[r186 HIST].
destruct HIST as[r188 HIST].
destruct HIST as[r190 HIST].
destruct HIST as[t193 HIST].
destruct HIST as[t195 HIST].
destruct HIST as[t197 HIST].
destruct HIST as[t199 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_40 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r184 r186 r188 r190 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r184 [A_r186 [A_r188 [A_r190 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r192:active_eq VL r192 (sem_r192 F Input Zero Weights H N Top Y B X))by(unfold sem_r192;rewrite HC1;apply active_fma;[exact A_r184|exact A_r106]).
assert(A_r194:active_eq VL r194 (sem_r194 F Input Zero Weights H N Top Y B X))by(unfold sem_r194;rewrite HC3;apply active_fma;[exact A_r186|exact A_r106]).
assert(A_r196:active_eq VL r196 (sem_r196 F Input Zero Weights H N Top Y B X))by(unfold sem_r196;rewrite HC5;apply active_fma;[exact A_r188|exact A_r106]).
assert(A_r198:active_eq VL r198 (sem_r198 F Input Zero Weights H N Top Y B X))by(unfold sem_r198;rewrite HC7;apply active_fma;[exact A_r190|exact A_r106]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_48 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r200 r202 r204 r206 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_48 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r200 r202 r204 r206 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r200 (sem_r200 F Input Zero Weights H N Top Y B X) /\
active_eq VL r202 (sem_r202 F Input Zero Weights H N Top Y B X) /\
active_eq VL r204 (sem_r204 F Input Zero Weights H N Top Y B X) /\
active_eq VL r206 (sem_r206 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r200 r202 r204 r206 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_48 in HIST.
destruct HIST as[r192 HIST].
destruct HIST as[r194 HIST].
destruct HIST as[r196 HIST].
destruct HIST as[r198 HIST].
destruct HIST as[t201 HIST].
destruct HIST as[t203 HIST].
destruct HIST as[t205 HIST].
destruct HIST as[t207 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_44 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r192 r194 r196 r198 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r192 [A_r194 [A_r196 [A_r198 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r200:active_eq VL r200 (sem_r200 F Input Zero Weights H N Top Y B X))by(unfold sem_r200;rewrite HC1;apply active_fma;[exact A_r192|exact A_r108]).
assert(A_r202:active_eq VL r202 (sem_r202 F Input Zero Weights H N Top Y B X))by(unfold sem_r202;rewrite HC3;apply active_fma;[exact A_r194|exact A_r108]).
assert(A_r204:active_eq VL r204 (sem_r204 F Input Zero Weights H N Top Y B X))by(unfold sem_r204;rewrite HC5;apply active_fma;[exact A_r196|exact A_r108]).
assert(A_r206:active_eq VL r206 (sem_r206 F Input Zero Weights H N Top Y B X))by(unfold sem_r206;rewrite HC7;apply active_fma;[exact A_r198|exact A_r108]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_52 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r214 r216 r218 r220 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_52 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r214 r216 r218 r220 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r214 (sem_r214 F Input Zero Weights H N Top Y B X) /\
active_eq VL r216 (sem_r216 F Input Zero Weights H N Top Y B X) /\
active_eq VL r218 (sem_r218 F Input Zero Weights H N Top Y B X) /\
active_eq VL r220 (sem_r220 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r214 r216 r218 r220 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_52 in HIST.
destruct HIST as[r200 HIST].
destruct HIST as[r202 HIST].
destruct HIST as[r204 HIST].
destruct HIST as[r206 HIST].
destruct HIST as[t209 HIST].
destruct HIST as[t211 HIST].
destruct HIST as[t213 HIST].
destruct HIST as[t215 HIST].
destruct HIST as[t217 HIST].
destruct HIST as[t219 HIST].
destruct HIST as[t221 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 HC13]]]]]]]]]]]]]].
pose proof(lift_b_merge_48 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r200 r202 r204 r206 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r200 [A_r202 [A_r204 [A_r206 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r208:active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X))by(unfold sem_r208;rewrite HC1;apply merge_column;[exact A_r0|exact A_r178|exact A_r22]).
assert(A_r210:active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X))by(unfold sem_r210;rewrite HC3;apply merge_column;[exact A_r0|exact A_r179|exact A_r22]).
assert(A_r212:active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X))by(unfold sem_r212;rewrite HC5;apply merge_column;[exact A_r0|exact A_r180|exact A_r22]).
assert(A_r214:active_eq VL r214 (sem_r214 F Input Zero Weights H N Top Y B X))by(unfold sem_r214;rewrite HC7;apply active_fma;[exact A_r200|exact A_r134]).
assert(A_r216:active_eq VL r216 (sem_r216 F Input Zero Weights H N Top Y B X))by(unfold sem_r216;rewrite HC9;apply active_fma;[exact A_r202|exact A_r134]).
assert(A_r218:active_eq VL r218 (sem_r218 F Input Zero Weights H N Top Y B X))by(unfold sem_r218;rewrite HC11;apply active_fma;[exact A_r204|exact A_r134]).
assert(A_r220:active_eq VL r220 (sem_r220 F Input Zero Weights H N Top Y B X))by(unfold sem_r220;rewrite HC13;apply active_fma;[exact A_r206|exact A_r134]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_56 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r222 r224 r226 r228 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_56 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r222 r224 r226 r228 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r222 (sem_r222 F Input Zero Weights H N Top Y B X) /\
active_eq VL r224 (sem_r224 F Input Zero Weights H N Top Y B X) /\
active_eq VL r226 (sem_r226 F Input Zero Weights H N Top Y B X) /\
active_eq VL r228 (sem_r228 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r222 r224 r226 r228 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_56 in HIST.
destruct HIST as[r214 HIST].
destruct HIST as[r216 HIST].
destruct HIST as[r218 HIST].
destruct HIST as[r220 HIST].
destruct HIST as[t223 HIST].
destruct HIST as[t225 HIST].
destruct HIST as[t227 HIST].
destruct HIST as[t229 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_52 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r214 r216 r218 r220 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r214 [A_r216 [A_r218 [A_r220 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r222:active_eq VL r222 (sem_r222 F Input Zero Weights H N Top Y B X))by(unfold sem_r222;rewrite HC1;apply active_fma;[exact A_r214|exact A_r136]).
assert(A_r224:active_eq VL r224 (sem_r224 F Input Zero Weights H N Top Y B X))by(unfold sem_r224;rewrite HC3;apply active_fma;[exact A_r216|exact A_r136]).
assert(A_r226:active_eq VL r226 (sem_r226 F Input Zero Weights H N Top Y B X))by(unfold sem_r226;rewrite HC5;apply active_fma;[exact A_r218|exact A_r136]).
assert(A_r228:active_eq VL r228 (sem_r228 F Input Zero Weights H N Top Y B X))by(unfold sem_r228;rewrite HC7;apply active_fma;[exact A_r220|exact A_r136]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_60 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r230 r232 r234 r236 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_60 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r230 r232 r234 r236 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r230 (sem_r230 F Input Zero Weights H N Top Y B X) /\
active_eq VL r232 (sem_r232 F Input Zero Weights H N Top Y B X) /\
active_eq VL r234 (sem_r234 F Input Zero Weights H N Top Y B X) /\
active_eq VL r236 (sem_r236 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r230 r232 r234 r236 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_60 in HIST.
destruct HIST as[r222 HIST].
destruct HIST as[r224 HIST].
destruct HIST as[r226 HIST].
destruct HIST as[r228 HIST].
destruct HIST as[t231 HIST].
destruct HIST as[t233 HIST].
destruct HIST as[t235 HIST].
destruct HIST as[t237 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_56 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r222 r224 r226 r228 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r222 [A_r224 [A_r226 [A_r228 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r230:active_eq VL r230 (sem_r230 F Input Zero Weights H N Top Y B X))by(unfold sem_r230;rewrite HC1;apply active_fma;[exact A_r222|exact A_r138]).
assert(A_r232:active_eq VL r232 (sem_r232 F Input Zero Weights H N Top Y B X))by(unfold sem_r232;rewrite HC3;apply active_fma;[exact A_r224|exact A_r138]).
assert(A_r234:active_eq VL r234 (sem_r234 F Input Zero Weights H N Top Y B X))by(unfold sem_r234;rewrite HC5;apply active_fma;[exact A_r226|exact A_r138]).
assert(A_r236:active_eq VL r236 (sem_r236 F Input Zero Weights H N Top Y B X))by(unfold sem_r236;rewrite HC7;apply active_fma;[exact A_r228|exact A_r138]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_64 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r244 r246 r248 r250 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_64 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r244 r246 r248 r250 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r244 (sem_r244 F Input Zero Weights H N Top Y B X) /\
active_eq VL r246 (sem_r246 F Input Zero Weights H N Top Y B X) /\
active_eq VL r248 (sem_r248 F Input Zero Weights H N Top Y B X) /\
active_eq VL r250 (sem_r250 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r244 r246 r248 r250 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_64 in HIST.
destruct HIST as[r230 HIST].
destruct HIST as[r232 HIST].
destruct HIST as[r234 HIST].
destruct HIST as[r236 HIST].
destruct HIST as[t239 HIST].
destruct HIST as[t241 HIST].
destruct HIST as[t243 HIST].
destruct HIST as[t245 HIST].
destruct HIST as[t247 HIST].
destruct HIST as[t249 HIST].
destruct HIST as[t251 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 HC13]]]]]]]]]]]]]].
pose proof(lift_b_merge_60 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r230 r232 r234 r236 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r230 [A_r232 [A_r234 [A_r236 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r238:active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X))by(unfold sem_r238;rewrite HC1;apply merge_column;[exact A_r0|exact A_r181|exact A_r30]).
assert(A_r240:active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X))by(unfold sem_r240;rewrite HC3;apply merge_column;[exact A_r0|exact A_r182|exact A_r30]).
assert(A_r242:active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X))by(unfold sem_r242;rewrite HC5;apply merge_column;[exact A_r0|exact A_r183|exact A_r30]).
assert(A_r244:active_eq VL r244 (sem_r244 F Input Zero Weights H N Top Y B X))by(unfold sem_r244;rewrite HC7;apply active_fma;[exact A_r230|exact A_r158]).
assert(A_r246:active_eq VL r246 (sem_r246 F Input Zero Weights H N Top Y B X))by(unfold sem_r246;rewrite HC9;apply active_fma;[exact A_r232|exact A_r158]).
assert(A_r248:active_eq VL r248 (sem_r248 F Input Zero Weights H N Top Y B X))by(unfold sem_r248;rewrite HC11;apply active_fma;[exact A_r234|exact A_r158]).
assert(A_r250:active_eq VL r250 (sem_r250 F Input Zero Weights H N Top Y B X))by(unfold sem_r250;rewrite HC13;apply active_fma;[exact A_r236|exact A_r158]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_68 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r252 r254 r256 r258 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_68 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r252 r254 r256 r258 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r252 (sem_r252 F Input Zero Weights H N Top Y B X) /\
active_eq VL r254 (sem_r254 F Input Zero Weights H N Top Y B X) /\
active_eq VL r256 (sem_r256 F Input Zero Weights H N Top Y B X) /\
active_eq VL r258 (sem_r258 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r252 r254 r256 r258 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HIST.
unfold b_merge_68 in HIST.
destruct HIST as[r244 HIST].
destruct HIST as[r246 HIST].
destruct HIST as[r248 HIST].
destruct HIST as[r250 HIST].
destruct HIST as[t253 HIST].
destruct HIST as[t255 HIST].
destruct HIST as[t257 HIST].
destruct HIST as[t259 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_64 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r244 r246 r248 r250 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r244 [A_r246 [A_r248 [A_r250 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r252:active_eq VL r252 (sem_r252 F Input Zero Weights H N Top Y B X))by(unfold sem_r252;rewrite HC1;apply active_fma;[exact A_r244|exact A_r162]).
assert(A_r254:active_eq VL r254 (sem_r254 F Input Zero Weights H N Top Y B X))by(unfold sem_r254;rewrite HC3;apply active_fma;[exact A_r246|exact A_r162]).
assert(A_r256:active_eq VL r256 (sem_r256 F Input Zero Weights H N Top Y B X))by(unfold sem_r256;rewrite HC5;apply active_fma;[exact A_r248|exact A_r162]).
assert(A_r258:active_eq VL r258 (sem_r258 F Input Zero Weights H N Top Y B X))by(unfold sem_r258;rewrite HC7;apply active_fma;[exact A_r250|exact A_r162]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_72 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r272 r274 r276 r278 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_72 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r272 r274 r276 r278 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r272 (sem_r272 F Input Zero Weights H N Top Y B X) /\
active_eq VL r274 (sem_r274 F Input Zero Weights H N Top Y B X) /\
active_eq VL r276 (sem_r276 F Input Zero Weights H N Top Y B X) /\
active_eq VL r278 (sem_r278 F Input Zero Weights H N Top Y B X) /\
active_eq VL r10 (sem_r10 F Input Zero Weights H N Top Y B X) /\
active_eq VL r12 (sem_r12 F Input Zero Weights H N Top Y B X) /\
active_eq VL r14 (sem_r14 F Input Zero Weights H N Top Y B X) /\
active_eq VL r16 (sem_r16 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r178 (sem_r178 F Input Zero Weights H N Top Y B X) /\
active_eq VL r179 (sem_r179 F Input Zero Weights H N Top Y B X) /\
active_eq VL r180 (sem_r180 F Input Zero Weights H N Top Y B X) /\
active_eq VL r181 (sem_r181 F Input Zero Weights H N Top Y B X) /\
active_eq VL r182 (sem_r182 F Input Zero Weights H N Top Y B X) /\
active_eq VL r183 (sem_r183 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r272 r274 r276 r278 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_72 in HIST.
destruct HIST as[r252 HIST].
destruct HIST as[r254 HIST].
destruct HIST as[r256 HIST].
destruct HIST as[r258 HIST].
destruct HIST as[t261 HIST].
destruct HIST as[t263 HIST].
destruct HIST as[t265 HIST].
destruct HIST as[t267 HIST].
destruct HIST as[t269 HIST].
destruct HIST as[t271 HIST].
destruct HIST as[t273 HIST].
destruct HIST as[t275 HIST].
destruct HIST as[t277 HIST].
destruct HIST as[t279 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 HC19]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_68 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r252 r254 r256 r258 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r252 [A_r254 [A_r256 [A_r258 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 A_r164]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r260:active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X))by(unfold sem_r260;rewrite HC1;apply slide_column;[lia|exact A_r178|unfold input_column;f_equal;f_equal;ring]).
assert(A_r262:active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X))by(unfold sem_r262;rewrite HC3;apply merge_column;[exact A_r0|exact A_r260|exact A_r38]).
assert(A_r264:active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X))by(unfold sem_r264;rewrite HC5;apply slide_column;[lia|exact A_r179|unfold input_column;f_equal;f_equal;ring]).
assert(A_r266:active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X))by(unfold sem_r266;rewrite HC7;apply merge_column;[exact A_r0|exact A_r264|exact A_r38]).
assert(A_r268:active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X))by(unfold sem_r268;rewrite HC9;apply slide_column;[lia|exact A_r180|unfold input_column;f_equal;f_equal;ring]).
assert(A_r270:active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X))by(unfold sem_r270;rewrite HC11;apply merge_column;[exact A_r0|exact A_r268|exact A_r38]).
assert(A_r272:active_eq VL r272 (sem_r272 F Input Zero Weights H N Top Y B X))by(unfold sem_r272;rewrite HC13;apply active_fma;[exact A_r252|exact A_r166]).
assert(A_r274:active_eq VL r274 (sem_r274 F Input Zero Weights H N Top Y B X))by(unfold sem_r274;rewrite HC15;apply active_fma;[exact A_r254|exact A_r166]).
assert(A_r276:active_eq VL r276 (sem_r276 F Input Zero Weights H N Top Y B X))by(unfold sem_r276;rewrite HC17;apply active_fma;[exact A_r256|exact A_r166]).
assert(A_r278:active_eq VL r278 (sem_r278 F Input Zero Weights H N Top Y B X))by(unfold sem_r278;rewrite HC19;apply active_fma;[exact A_r258|exact A_r166]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_80 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r288 r292 r296 r300 r290 r294 r298 r302 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_80 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r288 r292 r296 r300 r290 r294 r298 r302 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r288 (sem_r288 F Input Zero Weights H N Top Y B X) /\
active_eq VL r292 (sem_r292 F Input Zero Weights H N Top Y B X) /\
active_eq VL r296 (sem_r296 F Input Zero Weights H N Top Y B X) /\
active_eq VL r300 (sem_r300 F Input Zero Weights H N Top Y B X) /\
active_eq VL r290 (sem_r290 F Input Zero Weights H N Top Y B X) /\
active_eq VL r294 (sem_r294 F Input Zero Weights H N Top Y B X) /\
active_eq VL r298 (sem_r298 F Input Zero Weights H N Top Y B X) /\
active_eq VL r302 (sem_r302 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r288 r292 r296 r300 r290 r294 r298 r302 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_80 in HIST.
destruct HIST as[r10 HIST].
destruct HIST as[r12 HIST].
destruct HIST as[r14 HIST].
destruct HIST as[r16 HIST].
destruct HIST as[r176 HIST].
destruct HIST as[r178 HIST].
destruct HIST as[r179 HIST].
destruct HIST as[r180 HIST].
destruct HIST as[r181 HIST].
destruct HIST as[r182 HIST].
destruct HIST as[r183 HIST].
destruct HIST as[r272 HIST].
destruct HIST as[r274 HIST].
destruct HIST as[r276 HIST].
destruct HIST as[r278 HIST].
destruct HIST as[t281 HIST].
destruct HIST as[t289 HIST].
destruct HIST as[t291 HIST].
destruct HIST as[t293 HIST].
destruct HIST as[t295 HIST].
destruct HIST as[t297 HIST].
destruct HIST as[t299 HIST].
destruct HIST as[t301 HIST].
destruct HIST as[t303 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 [HC19 [HC20 [HC21 [HC22 HC23]]]]]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_72 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r272 r274 r276 r278 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r272 [A_r274 [A_r276 [A_r278 [A_r10 [A_r12 [A_r14 [A_r16 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r178 [A_r179 [A_r180 [A_r181 [A_r182 [A_r183 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r282:active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X))by(unfold sem_r282;rewrite HC2, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+3)) N X t281 0 0);try assumption;lia).
assert(A_r283:active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X))by(unfold sem_r283;rewrite HC3, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+3)) N X t281 0 1);try assumption;lia).
assert(A_r284:active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X))by(unfold sem_r284;rewrite HC4, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+3)) N X t281 0 2);try assumption;lia).
assert(A_r285:active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X))by(unfold sem_r285;rewrite HC5, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+3)) N X t281 1 0);try assumption;lia).
assert(A_r286:active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X))by(unfold sem_r286;rewrite HC6, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+3)) N X t281 1 1);try assumption;lia).
assert(A_r287:active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X))by(unfold sem_r287;rewrite HC7, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+3)) N X t281 1 2);try assumption;lia).
assert(A_r288:active_eq VL r288 (sem_r288 F Input Zero Weights H N Top Y B X))by(unfold sem_r288;rewrite HC9;apply active_fma;[exact A_r272|exact A_r208]).
assert(A_r290:active_eq VL r290 (sem_r290 F Input Zero Weights H N Top Y B X))by(unfold sem_r290;rewrite HC11;apply active_fma;[exact A_r10|exact A_r208]).
assert(A_r292:active_eq VL r292 (sem_r292 F Input Zero Weights H N Top Y B X))by(unfold sem_r292;rewrite HC13;apply active_fma;[exact A_r274|exact A_r208]).
assert(A_r294:active_eq VL r294 (sem_r294 F Input Zero Weights H N Top Y B X))by(unfold sem_r294;rewrite HC15;apply active_fma;[exact A_r12|exact A_r208]).
assert(A_r296:active_eq VL r296 (sem_r296 F Input Zero Weights H N Top Y B X))by(unfold sem_r296;rewrite HC17;apply active_fma;[exact A_r276|exact A_r208]).
assert(A_r298:active_eq VL r298 (sem_r298 F Input Zero Weights H N Top Y B X))by(unfold sem_r298;rewrite HC19;apply active_fma;[exact A_r14|exact A_r208]).
assert(A_r300:active_eq VL r300 (sem_r300 F Input Zero Weights H N Top Y B X))by(unfold sem_r300;rewrite HC21;apply active_fma;[exact A_r278|exact A_r208]).
assert(A_r302:active_eq VL r302 (sem_r302 F Input Zero Weights H N Top Y B X))by(unfold sem_r302;rewrite HC23;apply active_fma;[exact A_r16|exact A_r208]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_88 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r304 r308 r312 r316 r306 r310 r314 r318 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_88 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r304 r308 r312 r316 r306 r310 r314 r318 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r304 (sem_r304 F Input Zero Weights H N Top Y B X) /\
active_eq VL r308 (sem_r308 F Input Zero Weights H N Top Y B X) /\
active_eq VL r312 (sem_r312 F Input Zero Weights H N Top Y B X) /\
active_eq VL r316 (sem_r316 F Input Zero Weights H N Top Y B X) /\
active_eq VL r306 (sem_r306 F Input Zero Weights H N Top Y B X) /\
active_eq VL r310 (sem_r310 F Input Zero Weights H N Top Y B X) /\
active_eq VL r314 (sem_r314 F Input Zero Weights H N Top Y B X) /\
active_eq VL r318 (sem_r318 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r304 r308 r312 r316 r306 r310 r314 r318 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_88 in HIST.
destruct HIST as[r288 HIST].
destruct HIST as[r290 HIST].
destruct HIST as[r292 HIST].
destruct HIST as[r294 HIST].
destruct HIST as[r296 HIST].
destruct HIST as[r298 HIST].
destruct HIST as[r300 HIST].
destruct HIST as[r302 HIST].
destruct HIST as[t305 HIST].
destruct HIST as[t307 HIST].
destruct HIST as[t309 HIST].
destruct HIST as[t311 HIST].
destruct HIST as[t313 HIST].
destruct HIST as[t315 HIST].
destruct HIST as[t317 HIST].
destruct HIST as[t319 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_80 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r288 r292 r296 r300 r290 r294 r298 r302 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r288 [A_r292 [A_r296 [A_r300 [A_r290 [A_r294 [A_r298 [A_r302 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r304:active_eq VL r304 (sem_r304 F Input Zero Weights H N Top Y B X))by(unfold sem_r304;rewrite HC1;apply active_fma;[exact A_r288|exact A_r210]).
assert(A_r306:active_eq VL r306 (sem_r306 F Input Zero Weights H N Top Y B X))by(unfold sem_r306;rewrite HC3;apply active_fma;[exact A_r290|exact A_r210]).
assert(A_r308:active_eq VL r308 (sem_r308 F Input Zero Weights H N Top Y B X))by(unfold sem_r308;rewrite HC5;apply active_fma;[exact A_r292|exact A_r210]).
assert(A_r310:active_eq VL r310 (sem_r310 F Input Zero Weights H N Top Y B X))by(unfold sem_r310;rewrite HC7;apply active_fma;[exact A_r294|exact A_r210]).
assert(A_r312:active_eq VL r312 (sem_r312 F Input Zero Weights H N Top Y B X))by(unfold sem_r312;rewrite HC9;apply active_fma;[exact A_r296|exact A_r210]).
assert(A_r314:active_eq VL r314 (sem_r314 F Input Zero Weights H N Top Y B X))by(unfold sem_r314;rewrite HC11;apply active_fma;[exact A_r298|exact A_r210]).
assert(A_r316:active_eq VL r316 (sem_r316 F Input Zero Weights H N Top Y B X))by(unfold sem_r316;rewrite HC13;apply active_fma;[exact A_r300|exact A_r210]).
assert(A_r318:active_eq VL r318 (sem_r318 F Input Zero Weights H N Top Y B X))by(unfold sem_r318;rewrite HC15;apply active_fma;[exact A_r302|exact A_r210]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_96 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r320 r324 r328 r332 r322 r326 r330 r334 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_96 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r320 r324 r328 r332 r322 r326 r330 r334 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r320 (sem_r320 F Input Zero Weights H N Top Y B X) /\
active_eq VL r324 (sem_r324 F Input Zero Weights H N Top Y B X) /\
active_eq VL r328 (sem_r328 F Input Zero Weights H N Top Y B X) /\
active_eq VL r332 (sem_r332 F Input Zero Weights H N Top Y B X) /\
active_eq VL r322 (sem_r322 F Input Zero Weights H N Top Y B X) /\
active_eq VL r326 (sem_r326 F Input Zero Weights H N Top Y B X) /\
active_eq VL r330 (sem_r330 F Input Zero Weights H N Top Y B X) /\
active_eq VL r334 (sem_r334 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r320 r324 r328 r332 r322 r326 r330 r334 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_96 in HIST.
destruct HIST as[r304 HIST].
destruct HIST as[r306 HIST].
destruct HIST as[r308 HIST].
destruct HIST as[r310 HIST].
destruct HIST as[r312 HIST].
destruct HIST as[r314 HIST].
destruct HIST as[r316 HIST].
destruct HIST as[r318 HIST].
destruct HIST as[t321 HIST].
destruct HIST as[t323 HIST].
destruct HIST as[t325 HIST].
destruct HIST as[t327 HIST].
destruct HIST as[t329 HIST].
destruct HIST as[t331 HIST].
destruct HIST as[t333 HIST].
destruct HIST as[t335 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_88 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r304 r308 r312 r316 r306 r310 r314 r318 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r304 [A_r308 [A_r312 [A_r316 [A_r306 [A_r310 [A_r314 [A_r318 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r320:active_eq VL r320 (sem_r320 F Input Zero Weights H N Top Y B X))by(unfold sem_r320;rewrite HC1;apply active_fma;[exact A_r304|exact A_r212]).
assert(A_r322:active_eq VL r322 (sem_r322 F Input Zero Weights H N Top Y B X))by(unfold sem_r322;rewrite HC3;apply active_fma;[exact A_r306|exact A_r212]).
assert(A_r324:active_eq VL r324 (sem_r324 F Input Zero Weights H N Top Y B X))by(unfold sem_r324;rewrite HC5;apply active_fma;[exact A_r308|exact A_r212]).
assert(A_r326:active_eq VL r326 (sem_r326 F Input Zero Weights H N Top Y B X))by(unfold sem_r326;rewrite HC7;apply active_fma;[exact A_r310|exact A_r212]).
assert(A_r328:active_eq VL r328 (sem_r328 F Input Zero Weights H N Top Y B X))by(unfold sem_r328;rewrite HC9;apply active_fma;[exact A_r312|exact A_r212]).
assert(A_r330:active_eq VL r330 (sem_r330 F Input Zero Weights H N Top Y B X))by(unfold sem_r330;rewrite HC11;apply active_fma;[exact A_r314|exact A_r212]).
assert(A_r332:active_eq VL r332 (sem_r332 F Input Zero Weights H N Top Y B X))by(unfold sem_r332;rewrite HC13;apply active_fma;[exact A_r316|exact A_r212]).
assert(A_r334:active_eq VL r334 (sem_r334 F Input Zero Weights H N Top Y B X))by(unfold sem_r334;rewrite HC15;apply active_fma;[exact A_r318|exact A_r212]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_104 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r342 r346 r350 r354 r344 r348 r352 r356 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_104 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r342 r346 r350 r354 r344 r348 r352 r356 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r342 (sem_r342 F Input Zero Weights H N Top Y B X) /\
active_eq VL r346 (sem_r346 F Input Zero Weights H N Top Y B X) /\
active_eq VL r350 (sem_r350 F Input Zero Weights H N Top Y B X) /\
active_eq VL r354 (sem_r354 F Input Zero Weights H N Top Y B X) /\
active_eq VL r344 (sem_r344 F Input Zero Weights H N Top Y B X) /\
active_eq VL r348 (sem_r348 F Input Zero Weights H N Top Y B X) /\
active_eq VL r352 (sem_r352 F Input Zero Weights H N Top Y B X) /\
active_eq VL r356 (sem_r356 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r342 r346 r350 r354 r344 r348 r352 r356 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_104 in HIST.
destruct HIST as[r320 HIST].
destruct HIST as[r322 HIST].
destruct HIST as[r324 HIST].
destruct HIST as[r326 HIST].
destruct HIST as[r328 HIST].
destruct HIST as[r330 HIST].
destruct HIST as[r332 HIST].
destruct HIST as[r334 HIST].
destruct HIST as[t337 HIST].
destruct HIST as[t339 HIST].
destruct HIST as[t341 HIST].
destruct HIST as[t343 HIST].
destruct HIST as[t345 HIST].
destruct HIST as[t347 HIST].
destruct HIST as[t349 HIST].
destruct HIST as[t351 HIST].
destruct HIST as[t353 HIST].
destruct HIST as[t355 HIST].
destruct HIST as[t357 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 [HC19 [HC20 HC21]]]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_96 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r320 r324 r328 r332 r322 r326 r330 r334 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r320 [A_r324 [A_r328 [A_r332 [A_r322 [A_r326 [A_r330 [A_r334 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r336:active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X))by(unfold sem_r336;rewrite HC1;apply merge_column;[exact A_r0|exact A_r282|exact A_r22]).
assert(A_r338:active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X))by(unfold sem_r338;rewrite HC3;apply merge_column;[exact A_r0|exact A_r283|exact A_r22]).
assert(A_r340:active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X))by(unfold sem_r340;rewrite HC5;apply merge_column;[exact A_r0|exact A_r284|exact A_r22]).
assert(A_r342:active_eq VL r342 (sem_r342 F Input Zero Weights H N Top Y B X))by(unfold sem_r342;rewrite HC7;apply active_fma;[exact A_r320|exact A_r238]).
assert(A_r344:active_eq VL r344 (sem_r344 F Input Zero Weights H N Top Y B X))by(unfold sem_r344;rewrite HC9;apply active_fma;[exact A_r322|exact A_r238]).
assert(A_r346:active_eq VL r346 (sem_r346 F Input Zero Weights H N Top Y B X))by(unfold sem_r346;rewrite HC11;apply active_fma;[exact A_r324|exact A_r238]).
assert(A_r348:active_eq VL r348 (sem_r348 F Input Zero Weights H N Top Y B X))by(unfold sem_r348;rewrite HC13;apply active_fma;[exact A_r326|exact A_r238]).
assert(A_r350:active_eq VL r350 (sem_r350 F Input Zero Weights H N Top Y B X))by(unfold sem_r350;rewrite HC15;apply active_fma;[exact A_r328|exact A_r238]).
assert(A_r352:active_eq VL r352 (sem_r352 F Input Zero Weights H N Top Y B X))by(unfold sem_r352;rewrite HC17;apply active_fma;[exact A_r330|exact A_r238]).
assert(A_r354:active_eq VL r354 (sem_r354 F Input Zero Weights H N Top Y B X))by(unfold sem_r354;rewrite HC19;apply active_fma;[exact A_r332|exact A_r238]).
assert(A_r356:active_eq VL r356 (sem_r356 F Input Zero Weights H N Top Y B X))by(unfold sem_r356;rewrite HC21;apply active_fma;[exact A_r334|exact A_r238]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_112 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r358 r362 r366 r370 r360 r364 r368 r372 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_112 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r358 r362 r366 r370 r360 r364 r368 r372 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r358 (sem_r358 F Input Zero Weights H N Top Y B X) /\
active_eq VL r362 (sem_r362 F Input Zero Weights H N Top Y B X) /\
active_eq VL r366 (sem_r366 F Input Zero Weights H N Top Y B X) /\
active_eq VL r370 (sem_r370 F Input Zero Weights H N Top Y B X) /\
active_eq VL r360 (sem_r360 F Input Zero Weights H N Top Y B X) /\
active_eq VL r364 (sem_r364 F Input Zero Weights H N Top Y B X) /\
active_eq VL r368 (sem_r368 F Input Zero Weights H N Top Y B X) /\
active_eq VL r372 (sem_r372 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r358 r362 r366 r370 r360 r364 r368 r372 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_112 in HIST.
destruct HIST as[r342 HIST].
destruct HIST as[r344 HIST].
destruct HIST as[r346 HIST].
destruct HIST as[r348 HIST].
destruct HIST as[r350 HIST].
destruct HIST as[r352 HIST].
destruct HIST as[r354 HIST].
destruct HIST as[r356 HIST].
destruct HIST as[t359 HIST].
destruct HIST as[t361 HIST].
destruct HIST as[t363 HIST].
destruct HIST as[t365 HIST].
destruct HIST as[t367 HIST].
destruct HIST as[t369 HIST].
destruct HIST as[t371 HIST].
destruct HIST as[t373 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_104 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r342 r346 r350 r354 r344 r348 r352 r356 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r342 [A_r346 [A_r350 [A_r354 [A_r344 [A_r348 [A_r352 [A_r356 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r358:active_eq VL r358 (sem_r358 F Input Zero Weights H N Top Y B X))by(unfold sem_r358;rewrite HC1;apply active_fma;[exact A_r342|exact A_r240]).
assert(A_r360:active_eq VL r360 (sem_r360 F Input Zero Weights H N Top Y B X))by(unfold sem_r360;rewrite HC3;apply active_fma;[exact A_r344|exact A_r240]).
assert(A_r362:active_eq VL r362 (sem_r362 F Input Zero Weights H N Top Y B X))by(unfold sem_r362;rewrite HC5;apply active_fma;[exact A_r346|exact A_r240]).
assert(A_r364:active_eq VL r364 (sem_r364 F Input Zero Weights H N Top Y B X))by(unfold sem_r364;rewrite HC7;apply active_fma;[exact A_r348|exact A_r240]).
assert(A_r366:active_eq VL r366 (sem_r366 F Input Zero Weights H N Top Y B X))by(unfold sem_r366;rewrite HC9;apply active_fma;[exact A_r350|exact A_r240]).
assert(A_r368:active_eq VL r368 (sem_r368 F Input Zero Weights H N Top Y B X))by(unfold sem_r368;rewrite HC11;apply active_fma;[exact A_r352|exact A_r240]).
assert(A_r370:active_eq VL r370 (sem_r370 F Input Zero Weights H N Top Y B X))by(unfold sem_r370;rewrite HC13;apply active_fma;[exact A_r354|exact A_r240]).
assert(A_r372:active_eq VL r372 (sem_r372 F Input Zero Weights H N Top Y B X))by(unfold sem_r372;rewrite HC15;apply active_fma;[exact A_r356|exact A_r240]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_120 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r374 r378 r382 r386 r376 r380 r384 r388 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_120 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r374 r378 r382 r386 r376 r380 r384 r388 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r374 (sem_r374 F Input Zero Weights H N Top Y B X) /\
active_eq VL r378 (sem_r378 F Input Zero Weights H N Top Y B X) /\
active_eq VL r382 (sem_r382 F Input Zero Weights H N Top Y B X) /\
active_eq VL r386 (sem_r386 F Input Zero Weights H N Top Y B X) /\
active_eq VL r376 (sem_r376 F Input Zero Weights H N Top Y B X) /\
active_eq VL r380 (sem_r380 F Input Zero Weights H N Top Y B X) /\
active_eq VL r384 (sem_r384 F Input Zero Weights H N Top Y B X) /\
active_eq VL r388 (sem_r388 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r374 r378 r382 r386 r376 r380 r384 r388 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_120 in HIST.
destruct HIST as[r358 HIST].
destruct HIST as[r360 HIST].
destruct HIST as[r362 HIST].
destruct HIST as[r364 HIST].
destruct HIST as[r366 HIST].
destruct HIST as[r368 HIST].
destruct HIST as[r370 HIST].
destruct HIST as[r372 HIST].
destruct HIST as[t375 HIST].
destruct HIST as[t377 HIST].
destruct HIST as[t379 HIST].
destruct HIST as[t381 HIST].
destruct HIST as[t383 HIST].
destruct HIST as[t385 HIST].
destruct HIST as[t387 HIST].
destruct HIST as[t389 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_112 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r358 r362 r366 r370 r360 r364 r368 r372 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r358 [A_r362 [A_r366 [A_r370 [A_r360 [A_r364 [A_r368 [A_r372 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r374:active_eq VL r374 (sem_r374 F Input Zero Weights H N Top Y B X))by(unfold sem_r374;rewrite HC1;apply active_fma;[exact A_r358|exact A_r242]).
assert(A_r376:active_eq VL r376 (sem_r376 F Input Zero Weights H N Top Y B X))by(unfold sem_r376;rewrite HC3;apply active_fma;[exact A_r360|exact A_r242]).
assert(A_r378:active_eq VL r378 (sem_r378 F Input Zero Weights H N Top Y B X))by(unfold sem_r378;rewrite HC5;apply active_fma;[exact A_r362|exact A_r242]).
assert(A_r380:active_eq VL r380 (sem_r380 F Input Zero Weights H N Top Y B X))by(unfold sem_r380;rewrite HC7;apply active_fma;[exact A_r364|exact A_r242]).
assert(A_r382:active_eq VL r382 (sem_r382 F Input Zero Weights H N Top Y B X))by(unfold sem_r382;rewrite HC9;apply active_fma;[exact A_r366|exact A_r242]).
assert(A_r384:active_eq VL r384 (sem_r384 F Input Zero Weights H N Top Y B X))by(unfold sem_r384;rewrite HC11;apply active_fma;[exact A_r368|exact A_r242]).
assert(A_r386:active_eq VL r386 (sem_r386 F Input Zero Weights H N Top Y B X))by(unfold sem_r386;rewrite HC13;apply active_fma;[exact A_r370|exact A_r242]).
assert(A_r388:active_eq VL r388 (sem_r388 F Input Zero Weights H N Top Y B X))by(unfold sem_r388;rewrite HC15;apply active_fma;[exact A_r372|exact A_r242]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_128 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r396 r400 r404 r408 r398 r402 r406 r410 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_128 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r396 r400 r404 r408 r398 r402 r406 r410 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r396 (sem_r396 F Input Zero Weights H N Top Y B X) /\
active_eq VL r400 (sem_r400 F Input Zero Weights H N Top Y B X) /\
active_eq VL r404 (sem_r404 F Input Zero Weights H N Top Y B X) /\
active_eq VL r408 (sem_r408 F Input Zero Weights H N Top Y B X) /\
active_eq VL r398 (sem_r398 F Input Zero Weights H N Top Y B X) /\
active_eq VL r402 (sem_r402 F Input Zero Weights H N Top Y B X) /\
active_eq VL r406 (sem_r406 F Input Zero Weights H N Top Y B X) /\
active_eq VL r410 (sem_r410 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r396 r400 r404 r408 r398 r402 r406 r410 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_128 in HIST.
destruct HIST as[r374 HIST].
destruct HIST as[r376 HIST].
destruct HIST as[r378 HIST].
destruct HIST as[r380 HIST].
destruct HIST as[r382 HIST].
destruct HIST as[r384 HIST].
destruct HIST as[r386 HIST].
destruct HIST as[r388 HIST].
destruct HIST as[t391 HIST].
destruct HIST as[t393 HIST].
destruct HIST as[t395 HIST].
destruct HIST as[t397 HIST].
destruct HIST as[t399 HIST].
destruct HIST as[t401 HIST].
destruct HIST as[t403 HIST].
destruct HIST as[t405 HIST].
destruct HIST as[t407 HIST].
destruct HIST as[t409 HIST].
destruct HIST as[t411 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 [HC19 [HC20 HC21]]]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_120 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r374 r378 r382 r386 r376 r380 r384 r388 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r374 [A_r378 [A_r382 [A_r386 [A_r376 [A_r380 [A_r384 [A_r388 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r390:active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X))by(unfold sem_r390;rewrite HC1;apply merge_column;[exact A_r0|exact A_r285|exact A_r30]).
assert(A_r392:active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X))by(unfold sem_r392;rewrite HC3;apply merge_column;[exact A_r0|exact A_r286|exact A_r30]).
assert(A_r394:active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X))by(unfold sem_r394;rewrite HC5;apply merge_column;[exact A_r0|exact A_r287|exact A_r30]).
assert(A_r396:active_eq VL r396 (sem_r396 F Input Zero Weights H N Top Y B X))by(unfold sem_r396;rewrite HC7;apply active_fma;[exact A_r374|exact A_r262]).
assert(A_r398:active_eq VL r398 (sem_r398 F Input Zero Weights H N Top Y B X))by(unfold sem_r398;rewrite HC9;apply active_fma;[exact A_r376|exact A_r262]).
assert(A_r400:active_eq VL r400 (sem_r400 F Input Zero Weights H N Top Y B X))by(unfold sem_r400;rewrite HC11;apply active_fma;[exact A_r378|exact A_r262]).
assert(A_r402:active_eq VL r402 (sem_r402 F Input Zero Weights H N Top Y B X))by(unfold sem_r402;rewrite HC13;apply active_fma;[exact A_r380|exact A_r262]).
assert(A_r404:active_eq VL r404 (sem_r404 F Input Zero Weights H N Top Y B X))by(unfold sem_r404;rewrite HC15;apply active_fma;[exact A_r382|exact A_r262]).
assert(A_r406:active_eq VL r406 (sem_r406 F Input Zero Weights H N Top Y B X))by(unfold sem_r406;rewrite HC17;apply active_fma;[exact A_r384|exact A_r262]).
assert(A_r408:active_eq VL r408 (sem_r408 F Input Zero Weights H N Top Y B X))by(unfold sem_r408;rewrite HC19;apply active_fma;[exact A_r386|exact A_r262]).
assert(A_r410:active_eq VL r410 (sem_r410 F Input Zero Weights H N Top Y B X))by(unfold sem_r410;rewrite HC21;apply active_fma;[exact A_r388|exact A_r262]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_136 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r412 r416 r420 r424 r414 r418 r422 r426 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_136 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r412 r416 r420 r424 r414 r418 r422 r426 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r412 (sem_r412 F Input Zero Weights H N Top Y B X) /\
active_eq VL r416 (sem_r416 F Input Zero Weights H N Top Y B X) /\
active_eq VL r420 (sem_r420 F Input Zero Weights H N Top Y B X) /\
active_eq VL r424 (sem_r424 F Input Zero Weights H N Top Y B X) /\
active_eq VL r414 (sem_r414 F Input Zero Weights H N Top Y B X) /\
active_eq VL r418 (sem_r418 F Input Zero Weights H N Top Y B X) /\
active_eq VL r422 (sem_r422 F Input Zero Weights H N Top Y B X) /\
active_eq VL r426 (sem_r426 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r412 r416 r420 r424 r414 r418 r422 r426 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HIST.
unfold b_merge_136 in HIST.
destruct HIST as[r396 HIST].
destruct HIST as[r398 HIST].
destruct HIST as[r400 HIST].
destruct HIST as[r402 HIST].
destruct HIST as[r404 HIST].
destruct HIST as[r406 HIST].
destruct HIST as[r408 HIST].
destruct HIST as[r410 HIST].
destruct HIST as[t413 HIST].
destruct HIST as[t415 HIST].
destruct HIST as[t417 HIST].
destruct HIST as[t419 HIST].
destruct HIST as[t421 HIST].
destruct HIST as[t423 HIST].
destruct HIST as[t425 HIST].
destruct HIST as[t427 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_128 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r396 r400 r404 r408 r398 r402 r406 r410 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r396 [A_r400 [A_r404 [A_r408 [A_r398 [A_r402 [A_r406 [A_r410 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r412:active_eq VL r412 (sem_r412 F Input Zero Weights H N Top Y B X))by(unfold sem_r412;rewrite HC1;apply active_fma;[exact A_r396|exact A_r266]).
assert(A_r414:active_eq VL r414 (sem_r414 F Input Zero Weights H N Top Y B X))by(unfold sem_r414;rewrite HC3;apply active_fma;[exact A_r398|exact A_r266]).
assert(A_r416:active_eq VL r416 (sem_r416 F Input Zero Weights H N Top Y B X))by(unfold sem_r416;rewrite HC5;apply active_fma;[exact A_r400|exact A_r266]).
assert(A_r418:active_eq VL r418 (sem_r418 F Input Zero Weights H N Top Y B X))by(unfold sem_r418;rewrite HC7;apply active_fma;[exact A_r402|exact A_r266]).
assert(A_r420:active_eq VL r420 (sem_r420 F Input Zero Weights H N Top Y B X))by(unfold sem_r420;rewrite HC9;apply active_fma;[exact A_r404|exact A_r266]).
assert(A_r422:active_eq VL r422 (sem_r422 F Input Zero Weights H N Top Y B X))by(unfold sem_r422;rewrite HC11;apply active_fma;[exact A_r406|exact A_r266]).
assert(A_r424:active_eq VL r424 (sem_r424 F Input Zero Weights H N Top Y B X))by(unfold sem_r424;rewrite HC13;apply active_fma;[exact A_r408|exact A_r266]).
assert(A_r426:active_eq VL r426 (sem_r426 F Input Zero Weights H N Top Y B X))by(unfold sem_r426;rewrite HC15;apply active_fma;[exact A_r410|exact A_r266]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_144 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r442 r446 r450 r454 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_144 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r442 r446 r450 r454 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r442 (sem_r442 F Input Zero Weights H N Top Y B X) /\
active_eq VL r446 (sem_r446 F Input Zero Weights H N Top Y B X) /\
active_eq VL r450 (sem_r450 F Input Zero Weights H N Top Y B X) /\
active_eq VL r454 (sem_r454 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r282 (sem_r282 F Input Zero Weights H N Top Y B X) /\
active_eq VL r283 (sem_r283 F Input Zero Weights H N Top Y B X) /\
active_eq VL r284 (sem_r284 F Input Zero Weights H N Top Y B X) /\
active_eq VL r285 (sem_r285 F Input Zero Weights H N Top Y B X) /\
active_eq VL r286 (sem_r286 F Input Zero Weights H N Top Y B X) /\
active_eq VL r287 (sem_r287 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r442 r446 r450 r454 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_144 in HIST.
destruct HIST as[r412 HIST].
destruct HIST as[r414 HIST].
destruct HIST as[r416 HIST].
destruct HIST as[r418 HIST].
destruct HIST as[r420 HIST].
destruct HIST as[r422 HIST].
destruct HIST as[r424 HIST].
destruct HIST as[r426 HIST].
destruct HIST as[t429 HIST].
destruct HIST as[t431 HIST].
destruct HIST as[t433 HIST].
destruct HIST as[t435 HIST].
destruct HIST as[t437 HIST].
destruct HIST as[t439 HIST].
destruct HIST as[t441 HIST].
destruct HIST as[t443 HIST].
destruct HIST as[t445 HIST].
destruct HIST as[t447 HIST].
destruct HIST as[t449 HIST].
destruct HIST as[t451 HIST].
destruct HIST as[t453 HIST].
destruct HIST as[t455 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 [HC19 [HC20 [HC21 [HC22 [HC23 [HC24 [HC25 [HC26 HC27]]]]]]]]]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_136 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r412 r416 r420 r424 r414 r418 r422 r426 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r412 [A_r416 [A_r420 [A_r424 [A_r414 [A_r418 [A_r422 [A_r426 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 A_r268]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r428:active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X))by(unfold sem_r428;rewrite HC1;apply slide_column;[lia|exact A_r282|unfold input_column;f_equal;f_equal;ring]).
assert(A_r430:active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X))by(unfold sem_r430;rewrite HC3;apply merge_column;[exact A_r0|exact A_r428|exact A_r38]).
assert(A_r432:active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X))by(unfold sem_r432;rewrite HC5;apply slide_column;[lia|exact A_r283|unfold input_column;f_equal;f_equal;ring]).
assert(A_r434:active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X))by(unfold sem_r434;rewrite HC7;apply merge_column;[exact A_r0|exact A_r432|exact A_r38]).
assert(A_r436:active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X))by(unfold sem_r436;rewrite HC9;apply slide_column;[lia|exact A_r284|unfold input_column;f_equal;f_equal;ring]).
assert(A_r438:active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X))by(unfold sem_r438;rewrite HC11;apply merge_column;[exact A_r0|exact A_r436|exact A_r38]).
assert(A_r440:active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X))by(unfold sem_r440;rewrite HC13;apply active_fma;[exact A_r412|exact A_r270]).
assert(A_r442:active_eq VL r442 (sem_r442 F Input Zero Weights H N Top Y B X))by(unfold sem_r442;rewrite HC15;apply active_fma;[exact A_r414|exact A_r270]).
assert(A_r444:active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X))by(unfold sem_r444;rewrite HC17;apply active_fma;[exact A_r416|exact A_r270]).
assert(A_r446:active_eq VL r446 (sem_r446 F Input Zero Weights H N Top Y B X))by(unfold sem_r446;rewrite HC19;apply active_fma;[exact A_r418|exact A_r270]).
assert(A_r448:active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X))by(unfold sem_r448;rewrite HC21;apply active_fma;[exact A_r420|exact A_r270]).
assert(A_r450:active_eq VL r450 (sem_r450 F Input Zero Weights H N Top Y B X))by(unfold sem_r450;rewrite HC23;apply active_fma;[exact A_r422|exact A_r270]).
assert(A_r452:active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X))by(unfold sem_r452;rewrite HC25;apply active_fma;[exact A_r424|exact A_r270]).
assert(A_r454:active_eq VL r454 (sem_r454 F Input Zero Weights H N Top Y B X))by(unfold sem_r454;rewrite HC27;apply active_fma;[exact A_r426|exact A_r270]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_148 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r464 r466 r468 r470 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_148 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r464 r466 r468 r470 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r464 (sem_r464 F Input Zero Weights H N Top Y B X) /\
active_eq VL r466 (sem_r466 F Input Zero Weights H N Top Y B X) /\
active_eq VL r468 (sem_r468 F Input Zero Weights H N Top Y B X) /\
active_eq VL r470 (sem_r470 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r464 r466 r468 r470 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_148 in HIST.
destruct HIST as[r280 HIST].
destruct HIST as[r282 HIST].
destruct HIST as[r283 HIST].
destruct HIST as[r284 HIST].
destruct HIST as[r285 HIST].
destruct HIST as[r286 HIST].
destruct HIST as[r287 HIST].
destruct HIST as[r442 HIST].
destruct HIST as[r446 HIST].
destruct HIST as[r450 HIST].
destruct HIST as[r454 HIST].
destruct HIST as[t457 HIST].
destruct HIST as[t465 HIST].
destruct HIST as[t467 HIST].
destruct HIST as[t469 HIST].
destruct HIST as[t471 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 HC15]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_144 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r442 r446 r450 r454 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r442 [A_r446 [A_r450 [A_r454 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r282 [A_r283 [A_r284 [A_r285 [A_r286 [A_r287 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r458:active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X))by(unfold sem_r458;rewrite HC2, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+4)) N X t457 0 0);try assumption;lia).
assert(A_r459:active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X))by(unfold sem_r459;rewrite HC3, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+4)) N X t457 0 1);try assumption;lia).
assert(A_r460:active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X))by(unfold sem_r460;rewrite HC4, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+4)) N X t457 0 2);try assumption;lia).
assert(A_r461:active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X))by(unfold sem_r461;rewrite HC5, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+4)) N X t457 1 0);try assumption;lia).
assert(A_r462:active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X))by(unfold sem_r462;rewrite HC6, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+4)) N X t457 1 1);try assumption;lia).
assert(A_r463:active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X))by(unfold sem_r463;rewrite HC7, HC1;apply(segment_column Vmax VL F (row_base Input Zero H N (2*Y-Top+4)) N X t457 1 2);try assumption;lia).
assert(A_r464:active_eq VL r464 (sem_r464 F Input Zero Weights H N Top Y B X))by(unfold sem_r464;rewrite HC9;apply active_fma;[exact A_r442|exact A_r336]).
assert(A_r466:active_eq VL r466 (sem_r466 F Input Zero Weights H N Top Y B X))by(unfold sem_r466;rewrite HC11;apply active_fma;[exact A_r446|exact A_r336]).
assert(A_r468:active_eq VL r468 (sem_r468 F Input Zero Weights H N Top Y B X))by(unfold sem_r468;rewrite HC13;apply active_fma;[exact A_r450|exact A_r336]).
assert(A_r470:active_eq VL r470 (sem_r470 F Input Zero Weights H N Top Y B X))by(unfold sem_r470;rewrite HC15;apply active_fma;[exact A_r454|exact A_r336]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_152 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r472 r474 r476 r478 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_152 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r472 r474 r476 r478 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r472 (sem_r472 F Input Zero Weights H N Top Y B X) /\
active_eq VL r474 (sem_r474 F Input Zero Weights H N Top Y B X) /\
active_eq VL r476 (sem_r476 F Input Zero Weights H N Top Y B X) /\
active_eq VL r478 (sem_r478 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r472 r474 r476 r478 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_152 in HIST.
destruct HIST as[r464 HIST].
destruct HIST as[r466 HIST].
destruct HIST as[r468 HIST].
destruct HIST as[r470 HIST].
destruct HIST as[t473 HIST].
destruct HIST as[t475 HIST].
destruct HIST as[t477 HIST].
destruct HIST as[t479 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_148 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r464 r466 r468 r470 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r464 [A_r466 [A_r468 [A_r470 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r472:active_eq VL r472 (sem_r472 F Input Zero Weights H N Top Y B X))by(unfold sem_r472;rewrite HC1;apply active_fma;[exact A_r464|exact A_r338]).
assert(A_r474:active_eq VL r474 (sem_r474 F Input Zero Weights H N Top Y B X))by(unfold sem_r474;rewrite HC3;apply active_fma;[exact A_r466|exact A_r338]).
assert(A_r476:active_eq VL r476 (sem_r476 F Input Zero Weights H N Top Y B X))by(unfold sem_r476;rewrite HC5;apply active_fma;[exact A_r468|exact A_r338]).
assert(A_r478:active_eq VL r478 (sem_r478 F Input Zero Weights H N Top Y B X))by(unfold sem_r478;rewrite HC7;apply active_fma;[exact A_r470|exact A_r338]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_156 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r480 r482 r484 r486 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_156 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r480 r482 r484 r486 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r480 (sem_r480 F Input Zero Weights H N Top Y B X) /\
active_eq VL r482 (sem_r482 F Input Zero Weights H N Top Y B X) /\
active_eq VL r484 (sem_r484 F Input Zero Weights H N Top Y B X) /\
active_eq VL r486 (sem_r486 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r480 r482 r484 r486 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_156 in HIST.
destruct HIST as[r472 HIST].
destruct HIST as[r474 HIST].
destruct HIST as[r476 HIST].
destruct HIST as[r478 HIST].
destruct HIST as[t481 HIST].
destruct HIST as[t483 HIST].
destruct HIST as[t485 HIST].
destruct HIST as[t487 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_152 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r472 r474 r476 r478 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r472 [A_r474 [A_r476 [A_r478 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r480:active_eq VL r480 (sem_r480 F Input Zero Weights H N Top Y B X))by(unfold sem_r480;rewrite HC1;apply active_fma;[exact A_r472|exact A_r340]).
assert(A_r482:active_eq VL r482 (sem_r482 F Input Zero Weights H N Top Y B X))by(unfold sem_r482;rewrite HC3;apply active_fma;[exact A_r474|exact A_r340]).
assert(A_r484:active_eq VL r484 (sem_r484 F Input Zero Weights H N Top Y B X))by(unfold sem_r484;rewrite HC5;apply active_fma;[exact A_r476|exact A_r340]).
assert(A_r486:active_eq VL r486 (sem_r486 F Input Zero Weights H N Top Y B X))by(unfold sem_r486;rewrite HC7;apply active_fma;[exact A_r478|exact A_r340]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_160 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r494 r496 r498 r500 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_160 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r494 r496 r498 r500 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r494 (sem_r494 F Input Zero Weights H N Top Y B X) /\
active_eq VL r496 (sem_r496 F Input Zero Weights H N Top Y B X) /\
active_eq VL r498 (sem_r498 F Input Zero Weights H N Top Y B X) /\
active_eq VL r500 (sem_r500 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r494 r496 r498 r500 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_160 in HIST.
destruct HIST as[r480 HIST].
destruct HIST as[r482 HIST].
destruct HIST as[r484 HIST].
destruct HIST as[r486 HIST].
destruct HIST as[t489 HIST].
destruct HIST as[t491 HIST].
destruct HIST as[t493 HIST].
destruct HIST as[t495 HIST].
destruct HIST as[t497 HIST].
destruct HIST as[t499 HIST].
destruct HIST as[t501 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 HC13]]]]]]]]]]]]]].
pose proof(lift_b_merge_156 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r480 r482 r484 r486 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r480 [A_r482 [A_r484 [A_r486 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r488:active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X))by(unfold sem_r488;rewrite HC1;apply merge_column;[exact A_r0|exact A_r458|exact A_r22]).
assert(A_r490:active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X))by(unfold sem_r490;rewrite HC3;apply merge_column;[exact A_r0|exact A_r459|exact A_r22]).
assert(A_r492:active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X))by(unfold sem_r492;rewrite HC5;apply merge_column;[exact A_r0|exact A_r460|exact A_r22]).
assert(A_r494:active_eq VL r494 (sem_r494 F Input Zero Weights H N Top Y B X))by(unfold sem_r494;rewrite HC7;apply active_fma;[exact A_r480|exact A_r390]).
assert(A_r496:active_eq VL r496 (sem_r496 F Input Zero Weights H N Top Y B X))by(unfold sem_r496;rewrite HC9;apply active_fma;[exact A_r482|exact A_r390]).
assert(A_r498:active_eq VL r498 (sem_r498 F Input Zero Weights H N Top Y B X))by(unfold sem_r498;rewrite HC11;apply active_fma;[exact A_r484|exact A_r390]).
assert(A_r500:active_eq VL r500 (sem_r500 F Input Zero Weights H N Top Y B X))by(unfold sem_r500;rewrite HC13;apply active_fma;[exact A_r486|exact A_r390]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_164 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r502 r504 r506 r508 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_164 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r502 r504 r506 r508 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r502 (sem_r502 F Input Zero Weights H N Top Y B X) /\
active_eq VL r504 (sem_r504 F Input Zero Weights H N Top Y B X) /\
active_eq VL r506 (sem_r506 F Input Zero Weights H N Top Y B X) /\
active_eq VL r508 (sem_r508 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r502 r504 r506 r508 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_164 in HIST.
destruct HIST as[r494 HIST].
destruct HIST as[r496 HIST].
destruct HIST as[r498 HIST].
destruct HIST as[r500 HIST].
destruct HIST as[t503 HIST].
destruct HIST as[t505 HIST].
destruct HIST as[t507 HIST].
destruct HIST as[t509 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_160 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r494 r496 r498 r500 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r494 [A_r496 [A_r498 [A_r500 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r502:active_eq VL r502 (sem_r502 F Input Zero Weights H N Top Y B X))by(unfold sem_r502;rewrite HC1;apply active_fma;[exact A_r494|exact A_r392]).
assert(A_r504:active_eq VL r504 (sem_r504 F Input Zero Weights H N Top Y B X))by(unfold sem_r504;rewrite HC3;apply active_fma;[exact A_r496|exact A_r392]).
assert(A_r506:active_eq VL r506 (sem_r506 F Input Zero Weights H N Top Y B X))by(unfold sem_r506;rewrite HC5;apply active_fma;[exact A_r498|exact A_r392]).
assert(A_r508:active_eq VL r508 (sem_r508 F Input Zero Weights H N Top Y B X))by(unfold sem_r508;rewrite HC7;apply active_fma;[exact A_r500|exact A_r392]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_168 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r510 r512 r514 r516 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_168 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r510 r512 r514 r516 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r510 (sem_r510 F Input Zero Weights H N Top Y B X) /\
active_eq VL r512 (sem_r512 F Input Zero Weights H N Top Y B X) /\
active_eq VL r514 (sem_r514 F Input Zero Weights H N Top Y B X) /\
active_eq VL r516 (sem_r516 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r510 r512 r514 r516 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_168 in HIST.
destruct HIST as[r502 HIST].
destruct HIST as[r504 HIST].
destruct HIST as[r506 HIST].
destruct HIST as[r508 HIST].
destruct HIST as[t511 HIST].
destruct HIST as[t513 HIST].
destruct HIST as[t515 HIST].
destruct HIST as[t517 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_164 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r502 r504 r506 r508 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r502 [A_r504 [A_r506 [A_r508 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r510:active_eq VL r510 (sem_r510 F Input Zero Weights H N Top Y B X))by(unfold sem_r510;rewrite HC1;apply active_fma;[exact A_r502|exact A_r394]).
assert(A_r512:active_eq VL r512 (sem_r512 F Input Zero Weights H N Top Y B X))by(unfold sem_r512;rewrite HC3;apply active_fma;[exact A_r504|exact A_r394]).
assert(A_r514:active_eq VL r514 (sem_r514 F Input Zero Weights H N Top Y B X))by(unfold sem_r514;rewrite HC5;apply active_fma;[exact A_r506|exact A_r394]).
assert(A_r516:active_eq VL r516 (sem_r516 F Input Zero Weights H N Top Y B X))by(unfold sem_r516;rewrite HC7;apply active_fma;[exact A_r508|exact A_r394]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_172 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r524 r526 r528 r530 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_172 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r524 r526 r528 r530 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r524 (sem_r524 F Input Zero Weights H N Top Y B X) /\
active_eq VL r526 (sem_r526 F Input Zero Weights H N Top Y B X) /\
active_eq VL r528 (sem_r528 F Input Zero Weights H N Top Y B X) /\
active_eq VL r530 (sem_r530 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r524 r526 r528 r530 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_172 in HIST.
destruct HIST as[r510 HIST].
destruct HIST as[r512 HIST].
destruct HIST as[r514 HIST].
destruct HIST as[r516 HIST].
destruct HIST as[t519 HIST].
destruct HIST as[t521 HIST].
destruct HIST as[t523 HIST].
destruct HIST as[t525 HIST].
destruct HIST as[t527 HIST].
destruct HIST as[t529 HIST].
destruct HIST as[t531 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 HC13]]]]]]]]]]]]]].
pose proof(lift_b_merge_168 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r510 r512 r514 r516 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r510 [A_r512 [A_r514 [A_r516 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r518:active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X))by(unfold sem_r518;rewrite HC1;apply merge_column;[exact A_r0|exact A_r461|exact A_r30]).
assert(A_r520:active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X))by(unfold sem_r520;rewrite HC3;apply merge_column;[exact A_r0|exact A_r462|exact A_r30]).
assert(A_r522:active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X))by(unfold sem_r522;rewrite HC5;apply merge_column;[exact A_r0|exact A_r463|exact A_r30]).
assert(A_r524:active_eq VL r524 (sem_r524 F Input Zero Weights H N Top Y B X))by(unfold sem_r524;rewrite HC7;apply active_fma;[exact A_r510|exact A_r430]).
assert(A_r526:active_eq VL r526 (sem_r526 F Input Zero Weights H N Top Y B X))by(unfold sem_r526;rewrite HC9;apply active_fma;[exact A_r512|exact A_r430]).
assert(A_r528:active_eq VL r528 (sem_r528 F Input Zero Weights H N Top Y B X))by(unfold sem_r528;rewrite HC11;apply active_fma;[exact A_r514|exact A_r430]).
assert(A_r530:active_eq VL r530 (sem_r530 F Input Zero Weights H N Top Y B X))by(unfold sem_r530;rewrite HC13;apply active_fma;[exact A_r516|exact A_r430]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_176 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r532 r534 r536 r538 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_176 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r532 r534 r536 r538 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r532 (sem_r532 F Input Zero Weights H N Top Y B X) /\
active_eq VL r534 (sem_r534 F Input Zero Weights H N Top Y B X) /\
active_eq VL r536 (sem_r536 F Input Zero Weights H N Top Y B X) /\
active_eq VL r538 (sem_r538 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r532 r534 r536 r538 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HIST.
unfold b_merge_176 in HIST.
destruct HIST as[r524 HIST].
destruct HIST as[r526 HIST].
destruct HIST as[r528 HIST].
destruct HIST as[r530 HIST].
destruct HIST as[t533 HIST].
destruct HIST as[t535 HIST].
destruct HIST as[t537 HIST].
destruct HIST as[t539 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_172 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r524 r526 r528 r530 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r524 [A_r526 [A_r528 [A_r530 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r532:active_eq VL r532 (sem_r532 F Input Zero Weights H N Top Y B X))by(unfold sem_r532;rewrite HC1;apply active_fma;[exact A_r524|exact A_r434]).
assert(A_r534:active_eq VL r534 (sem_r534 F Input Zero Weights H N Top Y B X))by(unfold sem_r534;rewrite HC3;apply active_fma;[exact A_r526|exact A_r434]).
assert(A_r536:active_eq VL r536 (sem_r536 F Input Zero Weights H N Top Y B X))by(unfold sem_r536;rewrite HC5;apply active_fma;[exact A_r528|exact A_r434]).
assert(A_r538:active_eq VL r538 (sem_r538 F Input Zero Weights H N Top Y B X))by(unfold sem_r538;rewrite HC7;apply active_fma;[exact A_r530|exact A_r434]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_180 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r552 r554 r556 r558 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_180 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r552 r554 r556 r558 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r552 (sem_r552 F Input Zero Weights H N Top Y B X) /\
active_eq VL r554 (sem_r554 F Input Zero Weights H N Top Y B X) /\
active_eq VL r556 (sem_r556 F Input Zero Weights H N Top Y B X) /\
active_eq VL r558 (sem_r558 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r552 r554 r556 r558 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_180 in HIST.
destruct HIST as[r532 HIST].
destruct HIST as[r534 HIST].
destruct HIST as[r536 HIST].
destruct HIST as[r538 HIST].
destruct HIST as[t541 HIST].
destruct HIST as[t543 HIST].
destruct HIST as[t545 HIST].
destruct HIST as[t547 HIST].
destruct HIST as[t549 HIST].
destruct HIST as[t551 HIST].
destruct HIST as[t553 HIST].
destruct HIST as[t555 HIST].
destruct HIST as[t557 HIST].
destruct HIST as[t559 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 [HC7 [HC8 [HC9 [HC10 [HC11 [HC12 [HC13 [HC14 [HC15 [HC16 [HC17 [HC18 HC19]]]]]]]]]]]]]]]]]]]].
pose proof(lift_b_merge_176 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r532 r534 r536 r538 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r532 [A_r534 [A_r536 [A_r538 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 A_r436]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r540:active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X))by(unfold sem_r540;rewrite HC1;apply slide_column;[lia|exact A_r458|unfold input_column;f_equal;f_equal;ring]).
assert(A_r542:active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X))by(unfold sem_r542;rewrite HC3;apply merge_column;[exact A_r0|exact A_r540|exact A_r38]).
assert(A_r544:active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X))by(unfold sem_r544;rewrite HC5;apply slide_column;[lia|exact A_r459|unfold input_column;f_equal;f_equal;ring]).
assert(A_r546:active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X))by(unfold sem_r546;rewrite HC7;apply merge_column;[exact A_r0|exact A_r544|exact A_r38]).
assert(A_r548:active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X))by(unfold sem_r548;rewrite HC9;apply slide_column;[lia|exact A_r460|unfold input_column;f_equal;f_equal;ring]).
assert(A_r550:active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X))by(unfold sem_r550;rewrite HC11;apply merge_column;[exact A_r0|exact A_r548|exact A_r38]).
assert(A_r552:active_eq VL r552 (sem_r552 F Input Zero Weights H N Top Y B X))by(unfold sem_r552;rewrite HC13;apply active_fma;[exact A_r532|exact A_r438]).
assert(A_r554:active_eq VL r554 (sem_r554 F Input Zero Weights H N Top Y B X))by(unfold sem_r554;rewrite HC15;apply active_fma;[exact A_r534|exact A_r438]).
assert(A_r556:active_eq VL r556 (sem_r556 F Input Zero Weights H N Top Y B X))by(unfold sem_r556;rewrite HC17;apply active_fma;[exact A_r536|exact A_r438]).
assert(A_r558:active_eq VL r558 (sem_r558 F Input Zero Weights H N Top Y B X))by(unfold sem_r558;rewrite HC19;apply active_fma;[exact A_r538|exact A_r438]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_184 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r560 r562 r564 r566 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_184 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r560 r562 r564 r566 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r560 (sem_r560 F Input Zero Weights H N Top Y B X) /\
active_eq VL r562 (sem_r562 F Input Zero Weights H N Top Y B X) /\
active_eq VL r564 (sem_r564 F Input Zero Weights H N Top Y B X) /\
active_eq VL r566 (sem_r566 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r560 r562 r564 r566 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_184 in HIST.
destruct HIST as[r552 HIST].
destruct HIST as[r554 HIST].
destruct HIST as[r556 HIST].
destruct HIST as[r558 HIST].
destruct HIST as[t561 HIST].
destruct HIST as[t563 HIST].
destruct HIST as[t565 HIST].
destruct HIST as[t567 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_180 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r552 r554 r556 r558 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r552 [A_r554 [A_r556 [A_r558 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r560:active_eq VL r560 (sem_r560 F Input Zero Weights H N Top Y B X))by(unfold sem_r560;rewrite HC1;apply active_fma;[exact A_r552|exact A_r488]).
assert(A_r562:active_eq VL r562 (sem_r562 F Input Zero Weights H N Top Y B X))by(unfold sem_r562;rewrite HC3;apply active_fma;[exact A_r554|exact A_r488]).
assert(A_r564:active_eq VL r564 (sem_r564 F Input Zero Weights H N Top Y B X))by(unfold sem_r564;rewrite HC5;apply active_fma;[exact A_r556|exact A_r488]).
assert(A_r566:active_eq VL r566 (sem_r566 F Input Zero Weights H N Top Y B X))by(unfold sem_r566;rewrite HC7;apply active_fma;[exact A_r558|exact A_r488]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_188 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r568 r570 r572 r574 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_188 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r568 r570 r572 r574 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r568 (sem_r568 F Input Zero Weights H N Top Y B X) /\
active_eq VL r570 (sem_r570 F Input Zero Weights H N Top Y B X) /\
active_eq VL r572 (sem_r572 F Input Zero Weights H N Top Y B X) /\
active_eq VL r574 (sem_r574 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r568 r570 r572 r574 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_188 in HIST.
destruct HIST as[r560 HIST].
destruct HIST as[r562 HIST].
destruct HIST as[r564 HIST].
destruct HIST as[r566 HIST].
destruct HIST as[t569 HIST].
destruct HIST as[t571 HIST].
destruct HIST as[t573 HIST].
destruct HIST as[t575 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_184 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r560 r562 r564 r566 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r560 [A_r562 [A_r564 [A_r566 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r568:active_eq VL r568 (sem_r568 F Input Zero Weights H N Top Y B X))by(unfold sem_r568;rewrite HC1;apply active_fma;[exact A_r560|exact A_r490]).
assert(A_r570:active_eq VL r570 (sem_r570 F Input Zero Weights H N Top Y B X))by(unfold sem_r570;rewrite HC3;apply active_fma;[exact A_r562|exact A_r490]).
assert(A_r572:active_eq VL r572 (sem_r572 F Input Zero Weights H N Top Y B X))by(unfold sem_r572;rewrite HC5;apply active_fma;[exact A_r564|exact A_r490]).
assert(A_r574:active_eq VL r574 (sem_r574 F Input Zero Weights H N Top Y B X))by(unfold sem_r574;rewrite HC7;apply active_fma;[exact A_r566|exact A_r490]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_192 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r576 r578 r580 r582 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_192 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r576 r578 r580 r582 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r576 (sem_r576 F Input Zero Weights H N Top Y B X) /\
active_eq VL r578 (sem_r578 F Input Zero Weights H N Top Y B X) /\
active_eq VL r580 (sem_r580 F Input Zero Weights H N Top Y B X) /\
active_eq VL r582 (sem_r582 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r576 r578 r580 r582 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_192 in HIST.
destruct HIST as[r568 HIST].
destruct HIST as[r570 HIST].
destruct HIST as[r572 HIST].
destruct HIST as[r574 HIST].
destruct HIST as[t577 HIST].
destruct HIST as[t579 HIST].
destruct HIST as[t581 HIST].
destruct HIST as[t583 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_188 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r568 r570 r572 r574 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r568 [A_r570 [A_r572 [A_r574 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r576:active_eq VL r576 (sem_r576 F Input Zero Weights H N Top Y B X))by(unfold sem_r576;rewrite HC1;apply active_fma;[exact A_r568|exact A_r492]).
assert(A_r578:active_eq VL r578 (sem_r578 F Input Zero Weights H N Top Y B X))by(unfold sem_r578;rewrite HC3;apply active_fma;[exact A_r570|exact A_r492]).
assert(A_r580:active_eq VL r580 (sem_r580 F Input Zero Weights H N Top Y B X))by(unfold sem_r580;rewrite HC5;apply active_fma;[exact A_r572|exact A_r492]).
assert(A_r582:active_eq VL r582 (sem_r582 F Input Zero Weights H N Top Y B X))by(unfold sem_r582;rewrite HC7;apply active_fma;[exact A_r574|exact A_r492]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_196 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r584 r586 r588 r590 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_196 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r584 r586 r588 r590 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r584 (sem_r584 F Input Zero Weights H N Top Y B X) /\
active_eq VL r586 (sem_r586 F Input Zero Weights H N Top Y B X) /\
active_eq VL r588 (sem_r588 F Input Zero Weights H N Top Y B X) /\
active_eq VL r590 (sem_r590 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r584 r586 r588 r590 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_196 in HIST.
destruct HIST as[r576 HIST].
destruct HIST as[r578 HIST].
destruct HIST as[r580 HIST].
destruct HIST as[r582 HIST].
destruct HIST as[t585 HIST].
destruct HIST as[t587 HIST].
destruct HIST as[t589 HIST].
destruct HIST as[t591 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_192 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r576 r578 r580 r582 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r576 [A_r578 [A_r580 [A_r582 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r584:active_eq VL r584 (sem_r584 F Input Zero Weights H N Top Y B X))by(unfold sem_r584;rewrite HC1;apply active_fma;[exact A_r576|exact A_r518]).
assert(A_r586:active_eq VL r586 (sem_r586 F Input Zero Weights H N Top Y B X))by(unfold sem_r586;rewrite HC3;apply active_fma;[exact A_r578|exact A_r518]).
assert(A_r588:active_eq VL r588 (sem_r588 F Input Zero Weights H N Top Y B X))by(unfold sem_r588;rewrite HC5;apply active_fma;[exact A_r580|exact A_r518]).
assert(A_r590:active_eq VL r590 (sem_r590 F Input Zero Weights H N Top Y B X))by(unfold sem_r590;rewrite HC7;apply active_fma;[exact A_r582|exact A_r518]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_200 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r592 r594 r596 r598 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_200 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r592 r594 r596 r598 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r592 (sem_r592 F Input Zero Weights H N Top Y B X) /\
active_eq VL r594 (sem_r594 F Input Zero Weights H N Top Y B X) /\
active_eq VL r596 (sem_r596 F Input Zero Weights H N Top Y B X) /\
active_eq VL r598 (sem_r598 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r592 r594 r596 r598 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_200 in HIST.
destruct HIST as[r584 HIST].
destruct HIST as[r586 HIST].
destruct HIST as[r588 HIST].
destruct HIST as[r590 HIST].
destruct HIST as[t593 HIST].
destruct HIST as[t595 HIST].
destruct HIST as[t597 HIST].
destruct HIST as[t599 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_196 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r584 r586 r588 r590 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r584 [A_r586 [A_r588 [A_r590 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r592:active_eq VL r592 (sem_r592 F Input Zero Weights H N Top Y B X))by(unfold sem_r592;rewrite HC1;apply active_fma;[exact A_r584|exact A_r520]).
assert(A_r594:active_eq VL r594 (sem_r594 F Input Zero Weights H N Top Y B X))by(unfold sem_r594;rewrite HC3;apply active_fma;[exact A_r586|exact A_r520]).
assert(A_r596:active_eq VL r596 (sem_r596 F Input Zero Weights H N Top Y B X))by(unfold sem_r596;rewrite HC5;apply active_fma;[exact A_r588|exact A_r520]).
assert(A_r598:active_eq VL r598 (sem_r598 F Input Zero Weights H N Top Y B X))by(unfold sem_r598;rewrite HC7;apply active_fma;[exact A_r590|exact A_r520]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_204 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r600 r602 r604 r606 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_204 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r600 r602 r604 r606 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r600 (sem_r600 F Input Zero Weights H N Top Y B X) /\
active_eq VL r602 (sem_r602 F Input Zero Weights H N Top Y B X) /\
active_eq VL r604 (sem_r604 F Input Zero Weights H N Top Y B X) /\
active_eq VL r606 (sem_r606 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r600 r602 r604 r606 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_204 in HIST.
destruct HIST as[r592 HIST].
destruct HIST as[r594 HIST].
destruct HIST as[r596 HIST].
destruct HIST as[r598 HIST].
destruct HIST as[t601 HIST].
destruct HIST as[t603 HIST].
destruct HIST as[t605 HIST].
destruct HIST as[t607 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_200 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r592 r594 r596 r598 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r592 [A_r594 [A_r596 [A_r598 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r600:active_eq VL r600 (sem_r600 F Input Zero Weights H N Top Y B X))by(unfold sem_r600;rewrite HC1;apply active_fma;[exact A_r592|exact A_r522]).
assert(A_r602:active_eq VL r602 (sem_r602 F Input Zero Weights H N Top Y B X))by(unfold sem_r602;rewrite HC3;apply active_fma;[exact A_r594|exact A_r522]).
assert(A_r604:active_eq VL r604 (sem_r604 F Input Zero Weights H N Top Y B X))by(unfold sem_r604;rewrite HC5;apply active_fma;[exact A_r596|exact A_r522]).
assert(A_r606:active_eq VL r606 (sem_r606 F Input Zero Weights H N Top Y B X))by(unfold sem_r606;rewrite HC7;apply active_fma;[exact A_r598|exact A_r522]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_208 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r608 r610 r612 r614 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_208 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r608 r610 r612 r614 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r608 (sem_r608 F Input Zero Weights H N Top Y B X) /\
active_eq VL r610 (sem_r610 F Input Zero Weights H N Top Y B X) /\
active_eq VL r612 (sem_r612 F Input Zero Weights H N Top Y B X) /\
active_eq VL r614 (sem_r614 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r608 r610 r612 r614 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_208 in HIST.
destruct HIST as[r600 HIST].
destruct HIST as[r602 HIST].
destruct HIST as[r604 HIST].
destruct HIST as[r606 HIST].
destruct HIST as[t609 HIST].
destruct HIST as[t611 HIST].
destruct HIST as[t613 HIST].
destruct HIST as[t615 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_204 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r600 r602 r604 r606 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r600 [A_r602 [A_r604 [A_r606 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r608:active_eq VL r608 (sem_r608 F Input Zero Weights H N Top Y B X))by(unfold sem_r608;rewrite HC1;apply active_fma;[exact A_r600|exact A_r542]).
assert(A_r610:active_eq VL r610 (sem_r610 F Input Zero Weights H N Top Y B X))by(unfold sem_r610;rewrite HC3;apply active_fma;[exact A_r602|exact A_r542]).
assert(A_r612:active_eq VL r612 (sem_r612 F Input Zero Weights H N Top Y B X))by(unfold sem_r612;rewrite HC5;apply active_fma;[exact A_r604|exact A_r542]).
assert(A_r614:active_eq VL r614 (sem_r614 F Input Zero Weights H N Top Y B X))by(unfold sem_r614;rewrite HC7;apply active_fma;[exact A_r606|exact A_r542]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_212 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r616 r618 r620 r622 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_212 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r616 r618 r620 r622 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r616 (sem_r616 F Input Zero Weights H N Top Y B X) /\
active_eq VL r618 (sem_r618 F Input Zero Weights H N Top Y B X) /\
active_eq VL r620 (sem_r620 F Input Zero Weights H N Top Y B X) /\
active_eq VL r622 (sem_r622 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r616 r618 r620 r622 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_212 in HIST.
destruct HIST as[r608 HIST].
destruct HIST as[r610 HIST].
destruct HIST as[r612 HIST].
destruct HIST as[r614 HIST].
destruct HIST as[t617 HIST].
destruct HIST as[t619 HIST].
destruct HIST as[t621 HIST].
destruct HIST as[t623 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_208 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r608 r610 r612 r614 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r608 [A_r610 [A_r612 [A_r614 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r616:active_eq VL r616 (sem_r616 F Input Zero Weights H N Top Y B X))by(unfold sem_r616;rewrite HC1;apply active_fma;[exact A_r608|exact A_r546]).
assert(A_r618:active_eq VL r618 (sem_r618 F Input Zero Weights H N Top Y B X))by(unfold sem_r618;rewrite HC3;apply active_fma;[exact A_r610|exact A_r546]).
assert(A_r620:active_eq VL r620 (sem_r620 F Input Zero Weights H N Top Y B X))by(unfold sem_r620;rewrite HC5;apply active_fma;[exact A_r612|exact A_r546]).
assert(A_r622:active_eq VL r622 (sem_r622 F Input Zero Weights H N Top Y B X))by(unfold sem_r622;rewrite HC7;apply active_fma;[exact A_r614|exact A_r546]).
repeat split;assumption.
Qed.

Lemma lift_b_merge_216 : forall (F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z),
1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
active_eq VL r0 (sem_r0 F Input Zero Weights H N Top Y B X) /\
active_eq VL r440 (sem_r440 F Input Zero Weights H N Top Y B X) /\
active_eq VL r444 (sem_r444 F Input Zero Weights H N Top Y B X) /\
active_eq VL r448 (sem_r448 F Input Zero Weights H N Top Y B X) /\
active_eq VL r452 (sem_r452 F Input Zero Weights H N Top Y B X) /\
active_eq VL r624 (sem_r624 F Input Zero Weights H N Top Y B X) /\
active_eq VL r626 (sem_r626 F Input Zero Weights H N Top Y B X) /\
active_eq VL r628 (sem_r628 F Input Zero Weights H N Top Y B X) /\
active_eq VL r630 (sem_r630 F Input Zero Weights H N Top Y B X) /\
active_eq VL r22 (sem_r22 F Input Zero Weights H N Top Y B X) /\
active_eq VL r18 (sem_r18 F Input Zero Weights H N Top Y B X) /\
active_eq VL r20 (sem_r20 F Input Zero Weights H N Top Y B X) /\
active_eq VL r24 (sem_r24 F Input Zero Weights H N Top Y B X) /\
active_eq VL r30 (sem_r30 F Input Zero Weights H N Top Y B X) /\
active_eq VL r26 (sem_r26 F Input Zero Weights H N Top Y B X) /\
active_eq VL r28 (sem_r28 F Input Zero Weights H N Top Y B X) /\
active_eq VL r32 (sem_r32 F Input Zero Weights H N Top Y B X) /\
active_eq VL r38 (sem_r38 F Input Zero Weights H N Top Y B X) /\
active_eq VL r34 (sem_r34 F Input Zero Weights H N Top Y B X) /\
active_eq VL r36 (sem_r36 F Input Zero Weights H N Top Y B X) /\
active_eq VL r48 (sem_r48 F Input Zero Weights H N Top Y B X) /\
active_eq VL r50 (sem_r50 F Input Zero Weights H N Top Y B X) /\
active_eq VL r52 (sem_r52 F Input Zero Weights H N Top Y B X) /\
active_eq VL r54 (sem_r54 F Input Zero Weights H N Top Y B X) /\
active_eq VL r56 (sem_r56 F Input Zero Weights H N Top Y B X) /\
active_eq VL r58 (sem_r58 F Input Zero Weights H N Top Y B X) /\
active_eq VL r62 (sem_r62 F Input Zero Weights H N Top Y B X) /\
active_eq VL r66 (sem_r66 F Input Zero Weights H N Top Y B X) /\
active_eq VL r70 (sem_r70 F Input Zero Weights H N Top Y B X) /\
active_eq VL r104 (sem_r104 F Input Zero Weights H N Top Y B X) /\
active_eq VL r106 (sem_r106 F Input Zero Weights H N Top Y B X) /\
active_eq VL r108 (sem_r108 F Input Zero Weights H N Top Y B X) /\
active_eq VL r134 (sem_r134 F Input Zero Weights H N Top Y B X) /\
active_eq VL r136 (sem_r136 F Input Zero Weights H N Top Y B X) /\
active_eq VL r138 (sem_r138 F Input Zero Weights H N Top Y B X) /\
active_eq VL r158 (sem_r158 F Input Zero Weights H N Top Y B X) /\
active_eq VL r162 (sem_r162 F Input Zero Weights H N Top Y B X) /\
active_eq VL r166 (sem_r166 F Input Zero Weights H N Top Y B X) /\
active_eq VL r208 (sem_r208 F Input Zero Weights H N Top Y B X) /\
active_eq VL r210 (sem_r210 F Input Zero Weights H N Top Y B X) /\
active_eq VL r212 (sem_r212 F Input Zero Weights H N Top Y B X) /\
active_eq VL r238 (sem_r238 F Input Zero Weights H N Top Y B X) /\
active_eq VL r240 (sem_r240 F Input Zero Weights H N Top Y B X) /\
active_eq VL r242 (sem_r242 F Input Zero Weights H N Top Y B X) /\
active_eq VL r262 (sem_r262 F Input Zero Weights H N Top Y B X) /\
active_eq VL r266 (sem_r266 F Input Zero Weights H N Top Y B X) /\
active_eq VL r270 (sem_r270 F Input Zero Weights H N Top Y B X) /\
active_eq VL r336 (sem_r336 F Input Zero Weights H N Top Y B X) /\
active_eq VL r338 (sem_r338 F Input Zero Weights H N Top Y B X) /\
active_eq VL r340 (sem_r340 F Input Zero Weights H N Top Y B X) /\
active_eq VL r390 (sem_r390 F Input Zero Weights H N Top Y B X) /\
active_eq VL r392 (sem_r392 F Input Zero Weights H N Top Y B X) /\
active_eq VL r394 (sem_r394 F Input Zero Weights H N Top Y B X) /\
active_eq VL r430 (sem_r430 F Input Zero Weights H N Top Y B X) /\
active_eq VL r434 (sem_r434 F Input Zero Weights H N Top Y B X) /\
active_eq VL r438 (sem_r438 F Input Zero Weights H N Top Y B X) /\
active_eq VL r488 (sem_r488 F Input Zero Weights H N Top Y B X) /\
active_eq VL r490 (sem_r490 F Input Zero Weights H N Top Y B X) /\
active_eq VL r492 (sem_r492 F Input Zero Weights H N Top Y B X) /\
active_eq VL r518 (sem_r518 F Input Zero Weights H N Top Y B X) /\
active_eq VL r520 (sem_r520 F Input Zero Weights H N Top Y B X) /\
active_eq VL r522 (sem_r522 F Input Zero Weights H N Top Y B X) /\
active_eq VL r542 (sem_r542 F Input Zero Weights H N Top Y B X) /\
active_eq VL r546 (sem_r546 F Input Zero Weights H N Top Y B X) /\
active_eq VL r550 (sem_r550 F Input Zero Weights H N Top Y B X) /\
active_eq VL r458 (sem_r458 F Input Zero Weights H N Top Y B X) /\
active_eq VL r459 (sem_r459 F Input Zero Weights H N Top Y B X) /\
active_eq VL r460 (sem_r460 F Input Zero Weights H N Top Y B X) /\
active_eq VL r461 (sem_r461 F Input Zero Weights H N Top Y B X) /\
active_eq VL r462 (sem_r462 F Input Zero Weights H N Top Y B X) /\
active_eq VL r463 (sem_r463 F Input Zero Weights H N Top Y B X) /\
active_eq VL r60 (sem_r60 F Input Zero Weights H N Top Y B X) /\
active_eq VL r64 (sem_r64 F Input Zero Weights H N Top Y B X) /\
active_eq VL r68 (sem_r68 F Input Zero Weights H N Top Y B X) /\
active_eq VL r156 (sem_r156 F Input Zero Weights H N Top Y B X) /\
active_eq VL r160 (sem_r160 F Input Zero Weights H N Top Y B X) /\
active_eq VL r164 (sem_r164 F Input Zero Weights H N Top Y B X) /\
active_eq VL r260 (sem_r260 F Input Zero Weights H N Top Y B X) /\
active_eq VL r264 (sem_r264 F Input Zero Weights H N Top Y B X) /\
active_eq VL r268 (sem_r268 F Input Zero Weights H N Top Y B X) /\
active_eq VL r428 (sem_r428 F Input Zero Weights H N Top Y B X) /\
active_eq VL r432 (sem_r432 F Input Zero Weights H N Top Y B X) /\
active_eq VL r436 (sem_r436 F Input Zero Weights H N Top Y B X) /\
active_eq VL r540 (sem_r540 F Input Zero Weights H N Top Y B X) /\
active_eq VL r544 (sem_r544 F Input Zero Weights H N Top Y B X) /\
active_eq VL r548 (sem_r548 F Input Zero Weights H N Top Y B X).
Proof.
intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST.
unfold b_merge_216 in HIST.
destruct HIST as[r616 HIST].
destruct HIST as[r618 HIST].
destruct HIST as[r620 HIST].
destruct HIST as[r622 HIST].
destruct HIST as[t625 HIST].
destruct HIST as[t627 HIST].
destruct HIST as[t629 HIST].
destruct HIST as[t631 HIST].
destruct HIST as [HPREV [HC0 [HC1 [HC2 [HC3 [HC4 [HC5 [HC6 HC7]]]]]]]].
pose proof(lift_b_merge_212 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r616 r618 r620 r622 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HPREV)as OLD.
destruct OLD as [A_r0 [A_r440 [A_r444 [A_r448 [A_r452 [A_r616 [A_r618 [A_r620 [A_r622 [A_r22 [A_r18 [A_r20 [A_r24 [A_r30 [A_r26 [A_r28 [A_r32 [A_r38 [A_r34 [A_r36 [A_r48 [A_r50 [A_r52 [A_r54 [A_r56 [A_r58 [A_r62 [A_r66 [A_r70 [A_r104 [A_r106 [A_r108 [A_r134 [A_r136 [A_r138 [A_r158 [A_r162 [A_r166 [A_r208 [A_r210 [A_r212 [A_r238 [A_r240 [A_r242 [A_r262 [A_r266 [A_r270 [A_r336 [A_r338 [A_r340 [A_r390 [A_r392 [A_r394 [A_r430 [A_r434 [A_r438 [A_r488 [A_r490 [A_r492 [A_r518 [A_r520 [A_r522 [A_r542 [A_r546 [A_r550 [A_r458 [A_r459 [A_r460 [A_r461 [A_r462 [A_r463 [A_r60 [A_r64 [A_r68 [A_r156 [A_r160 [A_r164 [A_r260 [A_r264 [A_r268 [A_r428 [A_r432 [A_r436 [A_r540 [A_r544 A_r548]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
assert(A_IX:active_eq VL IX (sem_IX F Input Zero Weights H N Top Y B X))by(intros k HK;rewrite HI by assumption;unfold sem_IX;f_equal;ring).
assert(A_r624:active_eq VL r624 (sem_r624 F Input Zero Weights H N Top Y B X))by(unfold sem_r624;rewrite HC1;apply active_fma;[exact A_r616|exact A_r550]).
assert(A_r626:active_eq VL r626 (sem_r626 F Input Zero Weights H N Top Y B X))by(unfold sem_r626;rewrite HC3;apply active_fma;[exact A_r618|exact A_r550]).
assert(A_r628:active_eq VL r628 (sem_r628 F Input Zero Weights H N Top Y B X))by(unfold sem_r628;rewrite HC5;apply active_fma;[exact A_r620|exact A_r550]).
assert(A_r630:active_eq VL r630 (sem_r630 F Input Zero Weights H N Top Y B X))by(unfold sem_r630;rewrite HC7;apply active_fma;[exact A_r622|exact A_r550]).
repeat split;assumption.
Qed.

Print Assumptions lift_b_merge_216.
