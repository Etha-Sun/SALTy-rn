(* Exact relational histories for annotation-only cutpoints. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
Local Open Scope Z_scope.
Definition merge_width_12 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r17 r18 r19 r20 r1 r2 r3 r4 r5 r6 r11 r16:list Z) : Prop :=
exists r0 r7 r8 r9 r10 r12 r13 r14 r15,
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+0) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r0) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+4) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r1) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K+0-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) r2) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K+0-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) r3) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K+0-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) r4) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K+0-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) r5) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K+0-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) r6) /\
(n_vfmaq_laneq_f32_rel r0 r1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 1 r7) /\
(n_vfmaq_laneq_f32_rel r0 r1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 r8) /\
(n_vfmaq_laneq_f32_rel r0 r1 r2 3 r9) /\
(n_vfmaq_laneq_f32_rel r0 r1 r4 3 r10) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+8) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r11) /\
(n_vfmaq_laneq_f32_rel r7 r11 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 1 r12) /\
(n_vfmaq_laneq_f32_rel r8 r11 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 1 r13) /\
(n_vfmaq_laneq_f32_rel r9 r11 r3 3 r14) /\
(n_vfmaq_laneq_f32_rel r10 r11 r5 3 r15) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+12) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r16) /\
(n_vfmaq_laneq_f32_rel r12 r16 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 r17) /\
(n_vfmaq_laneq_f32_rel r13 r16 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 1 r18) /\
(n_vfmaq_laneq_f32_rel r14 r16 r4 3 r19) /\
(n_vfmaq_laneq_f32_rel r15 r16 r6 3 r20).

Definition merge_width_24 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r37 r38 r39 r40 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36:list Z) : Prop :=
exists r17 r18 r19 r20 r27 r28 r29 r30 r32 r33 r34 r35,
(merge_width_12 F Input Zero Weights H N Top Cn Y B K r17 r18 r19 r20 r1 r2 r3 r4 r5 r6 r11 r16) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+16) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r21) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K+16-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) r22) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K+16-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) r23) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K+16-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) r24) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K+16-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) r25) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K+16-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) r26) /\
(n_vfmaq_laneq_f32_rel r17 r21 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 2 r27) /\
(n_vfmaq_laneq_f32_rel r18 r21 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 r28) /\
(n_vfmaq_laneq_f32_rel r19 r21 r22 0 r29) /\
(n_vfmaq_laneq_f32_rel r20 r21 r24 0 r30) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+20) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r31) /\
(n_vfmaq_laneq_f32_rel r27 r31 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 2 r32) /\
(n_vfmaq_laneq_f32_rel r28 r31 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 2 r33) /\
(n_vfmaq_laneq_f32_rel r29 r31 r23 0 r34) /\
(n_vfmaq_laneq_f32_rel r30 r31 r25 0 r35) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+24) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r36) /\
(n_vfmaq_laneq_f32_rel r32 r36 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 r37) /\
(n_vfmaq_laneq_f32_rel r33 r36 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 2 r38) /\
(n_vfmaq_laneq_f32_rel r34 r36 r24 0 r39) /\
(n_vfmaq_laneq_f32_rel r35 r36 r26 0 r40).

Definition merge_width_36 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r52 r53 r54 r55 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51:list Z) : Prop :=
exists r37 r38 r39 r40 r42 r43 r44 r45 r47 r48 r49 r50,
(merge_width_24 F Input Zero Weights H N Top Cn Y B K r37 r38 r39 r40 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+28) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r41) /\
(n_vfmaq_laneq_f32_rel r37 r41 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 3 r42) /\
(n_vfmaq_laneq_f32_rel r38 r41 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 r43) /\
(n_vfmaq_laneq_f32_rel r39 r41 r22 1 r44) /\
(n_vfmaq_laneq_f32_rel r40 r41 r24 1 r45) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+32) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r46) /\
(n_vfmaq_laneq_f32_rel r42 r46 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 3 r47) /\
(n_vfmaq_laneq_f32_rel r43 r46 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 3 r48) /\
(n_vfmaq_laneq_f32_rel r44 r46 r23 1 r49) /\
(n_vfmaq_laneq_f32_rel r45 r46 r25 1 r50) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+36) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r51) /\
(n_vfmaq_laneq_f32_rel r47 r51 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 r52) /\
(n_vfmaq_laneq_f32_rel r48 r51 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 3 r53) /\
(n_vfmaq_laneq_f32_rel r49 r51 r24 1 r54) /\
(n_vfmaq_laneq_f32_rel r50 r51 r26 1 r55).

Definition merge_width_48 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r67 r68 r69 r70 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66:list Z) : Prop :=
exists r52 r53 r54 r55 r57 r58 r59 r60 r62 r63 r64 r65,
(merge_width_36 F Input Zero Weights H N Top Cn Y B K r52 r53 r54 r55 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+40) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r56) /\
(n_vfmaq_laneq_f32_rel r52 r56 r2 0 r57) /\
(n_vfmaq_laneq_f32_rel r53 r56 r4 0 r58) /\
(n_vfmaq_laneq_f32_rel r54 r56 r22 2 r59) /\
(n_vfmaq_laneq_f32_rel r55 r56 r24 2 r60) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+44) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r61) /\
(n_vfmaq_laneq_f32_rel r57 r61 r3 0 r62) /\
(n_vfmaq_laneq_f32_rel r58 r61 r5 0 r63) /\
(n_vfmaq_laneq_f32_rel r59 r61 r23 2 r64) /\
(n_vfmaq_laneq_f32_rel r60 r61 r25 2 r65) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+48) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r66) /\
(n_vfmaq_laneq_f32_rel r62 r66 r4 0 r67) /\
(n_vfmaq_laneq_f32_rel r63 r66 r6 0 r68) /\
(n_vfmaq_laneq_f32_rel r64 r66 r24 2 r69) /\
(n_vfmaq_laneq_f32_rel r65 r66 r26 2 r70).

Definition merge_width_60 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r82 r83 r84 r85 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81:list Z) : Prop :=
exists r67 r68 r69 r70 r72 r73 r74 r75 r77 r78 r79 r80,
(merge_width_48 F Input Zero Weights H N Top Cn Y B K r67 r68 r69 r70 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+52) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r71) /\
(n_vfmaq_laneq_f32_rel r67 r71 r2 1 r72) /\
(n_vfmaq_laneq_f32_rel r68 r71 r4 1 r73) /\
(n_vfmaq_laneq_f32_rel r69 r71 r22 3 r74) /\
(n_vfmaq_laneq_f32_rel r70 r71 r24 3 r75) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+56) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r76) /\
(n_vfmaq_laneq_f32_rel r72 r76 r3 1 r77) /\
(n_vfmaq_laneq_f32_rel r73 r76 r5 1 r78) /\
(n_vfmaq_laneq_f32_rel r74 r76 r23 3 r79) /\
(n_vfmaq_laneq_f32_rel r75 r76 r25 3 r80) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+60) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r81) /\
(n_vfmaq_laneq_f32_rel r77 r81 r4 1 r82) /\
(n_vfmaq_laneq_f32_rel r78 r81 r6 1 r83) /\
(n_vfmaq_laneq_f32_rel r79 r81 r24 3 r84) /\
(n_vfmaq_laneq_f32_rel r80 r81 r26 3 r85).

Definition merge_width_72 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r102 r103 r104 r105 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101:list Z) : Prop :=
exists r82 r83 r84 r85 r92 r93 r94 r95 r97 r98 r99 r100,
(merge_width_60 F Input Zero Weights H N Top Cn Y B K r82 r83 r84 r85 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+64) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r86) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K+32-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) r87) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K+32-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) r88) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K+32-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) r89) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K+32-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) r90) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K+32-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) r91) /\
(n_vfmaq_laneq_f32_rel r82 r86 r2 2 r92) /\
(n_vfmaq_laneq_f32_rel r83 r86 r4 2 r93) /\
(n_vfmaq_laneq_f32_rel r84 r86 r87 0 r94) /\
(n_vfmaq_laneq_f32_rel r85 r86 r89 0 r95) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+68) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r96) /\
(n_vfmaq_laneq_f32_rel r92 r96 r3 2 r97) /\
(n_vfmaq_laneq_f32_rel r93 r96 r5 2 r98) /\
(n_vfmaq_laneq_f32_rel r94 r96 r88 0 r99) /\
(n_vfmaq_laneq_f32_rel r95 r96 r90 0 r100) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+72) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r101) /\
(n_vfmaq_laneq_f32_rel r97 r101 r4 2 r102) /\
(n_vfmaq_laneq_f32_rel r98 r101 r6 2 r103) /\
(n_vfmaq_laneq_f32_rel r99 r101 r89 0 r104) /\
(n_vfmaq_laneq_f32_rel r100 r101 r91 0 r105).

Definition merge_width_84 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r117 r118 r119 r120 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116:list Z) : Prop :=
exists r102 r103 r104 r105 r107 r108 r109 r110 r112 r113 r114 r115,
(merge_width_72 F Input Zero Weights H N Top Cn Y B K r102 r103 r104 r105 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+76) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r106) /\
(n_vfmaq_laneq_f32_rel r102 r106 r2 3 r107) /\
(n_vfmaq_laneq_f32_rel r103 r106 r4 3 r108) /\
(n_vfmaq_laneq_f32_rel r104 r106 r87 1 r109) /\
(n_vfmaq_laneq_f32_rel r105 r106 r89 1 r110) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+80) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r111) /\
(n_vfmaq_laneq_f32_rel r107 r111 r3 3 r112) /\
(n_vfmaq_laneq_f32_rel r108 r111 r5 3 r113) /\
(n_vfmaq_laneq_f32_rel r109 r111 r88 1 r114) /\
(n_vfmaq_laneq_f32_rel r110 r111 r90 1 r115) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+84) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r116) /\
(n_vfmaq_laneq_f32_rel r112 r116 r4 3 r117) /\
(n_vfmaq_laneq_f32_rel r113 r116 r6 3 r118) /\
(n_vfmaq_laneq_f32_rel r114 r116 r89 1 r119) /\
(n_vfmaq_laneq_f32_rel r115 r116 r91 1 r120).

Definition merge_width_96 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r132 r133 r134 r135 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131:list Z) : Prop :=
exists r117 r118 r119 r120 r122 r123 r124 r125 r127 r128 r129 r130,
(merge_width_84 F Input Zero Weights H N Top Cn Y B K r117 r118 r119 r120 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+88) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r121) /\
(n_vfmaq_laneq_f32_rel r117 r121 r22 0 r122) /\
(n_vfmaq_laneq_f32_rel r118 r121 r24 0 r123) /\
(n_vfmaq_laneq_f32_rel r119 r121 r87 2 r124) /\
(n_vfmaq_laneq_f32_rel r120 r121 r89 2 r125) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+92) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r126) /\
(n_vfmaq_laneq_f32_rel r122 r126 r23 0 r127) /\
(n_vfmaq_laneq_f32_rel r123 r126 r25 0 r128) /\
(n_vfmaq_laneq_f32_rel r124 r126 r88 2 r129) /\
(n_vfmaq_laneq_f32_rel r125 r126 r90 2 r130) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+96) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r131) /\
(n_vfmaq_laneq_f32_rel r127 r131 r24 0 r132) /\
(n_vfmaq_laneq_f32_rel r128 r131 r26 0 r133) /\
(n_vfmaq_laneq_f32_rel r129 r131 r89 2 r134) /\
(n_vfmaq_laneq_f32_rel r130 r131 r91 2 r135).

Definition merge_width_108 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146:list Z) : Prop :=
exists r132 r133 r134 r135 r137 r138 r139 r140 r142 r143 r144 r145,
(merge_width_96 F Input Zero Weights H N Top Cn Y B K r132 r133 r134 r135 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+100) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r136) /\
(n_vfmaq_laneq_f32_rel r132 r136 r22 1 r137) /\
(n_vfmaq_laneq_f32_rel r133 r136 r24 1 r138) /\
(n_vfmaq_laneq_f32_rel r134 r136 r87 3 r139) /\
(n_vfmaq_laneq_f32_rel r135 r136 r89 3 r140) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+104) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r141) /\
(n_vfmaq_laneq_f32_rel r137 r141 r23 1 r142) /\
(n_vfmaq_laneq_f32_rel r138 r141 r25 1 r143) /\
(n_vfmaq_laneq_f32_rel r139 r141 r88 3 r144) /\
(n_vfmaq_laneq_f32_rel r140 r141 r90 3 r145) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+108) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r146) /\
(n_vfmaq_laneq_f32_rel r142 r146 r24 1 r147) /\
(n_vfmaq_laneq_f32_rel r143 r146 r26 1 r148) /\
(n_vfmaq_laneq_f32_rel r144 r146 r89 3 r149) /\
(n_vfmaq_laneq_f32_rel r145 r146 r91 3 r150).
