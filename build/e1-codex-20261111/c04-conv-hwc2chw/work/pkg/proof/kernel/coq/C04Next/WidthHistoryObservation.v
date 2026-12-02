(* Generated from the sealed exact relational width histories. *)
From Coq Require Import ZArith List Bool Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeWidth.
From C04Actual Require Import LaneFacts RegisterObservation.
Local Open Scope Z_scope.
Local Opaque nl_fma n_vld1q_f32_mix_rel n_vfmaq_laneq_f32_rel.
Lemma carry_reg_range : forall F base n k, reg_range (width_carry F base n k).
Proof. intros; unfold width_carry; destruct (Z.eqb k 0); [apply mov_reg_range|apply load_reg_range]. Qed.
Lemma width_history_observe : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146:list Z),
merge_width_108 F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 ->
exists r0:list Z, (n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+0) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r0) /\
reg_observes r147 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j r0) (lane j r1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j r11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j r16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j r21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j r31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j r36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j r41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j r46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j r51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j r56) (lane 0 r2)) (lane j r61) (lane 0 r3)) (lane j r66) (lane 0 r4)) (lane j r71) (lane 1 r2)) (lane j r76) (lane 1 r3)) (lane j r81) (lane 1 r4)) (lane j r86) (lane 2 r2)) (lane j r96) (lane 2 r3)) (lane j r101) (lane 2 r4)) (lane j r106) (lane 3 r2)) (lane j r111) (lane 3 r3)) (lane j r116) (lane 3 r4)) (lane j r121) (lane 0 r22)) (lane j r126) (lane 0 r23)) (lane j r131) (lane 0 r24)) (lane j r136) (lane 1 r22)) (lane j r141) (lane 1 r23)) (lane j r146) (lane 1 r24))) /\
reg_observes r148 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j r0) (lane j r1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j r11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j r16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j r21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j r31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j r36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j r41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j r46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j r51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j r56) (lane 0 r4)) (lane j r61) (lane 0 r5)) (lane j r66) (lane 0 r6)) (lane j r71) (lane 1 r4)) (lane j r76) (lane 1 r5)) (lane j r81) (lane 1 r6)) (lane j r86) (lane 2 r4)) (lane j r96) (lane 2 r5)) (lane j r101) (lane 2 r6)) (lane j r106) (lane 3 r4)) (lane j r111) (lane 3 r5)) (lane j r116) (lane 3 r6)) (lane j r121) (lane 0 r24)) (lane j r126) (lane 0 r25)) (lane j r131) (lane 0 r26)) (lane j r136) (lane 1 r24)) (lane j r141) (lane 1 r25)) (lane j r146) (lane 1 r26))) /\
reg_observes r149 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j r0) (lane j r1) (lane 3 r2)) (lane j r11) (lane 3 r3)) (lane j r16) (lane 3 r4)) (lane j r21) (lane 0 r22)) (lane j r31) (lane 0 r23)) (lane j r36) (lane 0 r24)) (lane j r41) (lane 1 r22)) (lane j r46) (lane 1 r23)) (lane j r51) (lane 1 r24)) (lane j r56) (lane 2 r22)) (lane j r61) (lane 2 r23)) (lane j r66) (lane 2 r24)) (lane j r71) (lane 3 r22)) (lane j r76) (lane 3 r23)) (lane j r81) (lane 3 r24)) (lane j r86) (lane 0 r87)) (lane j r96) (lane 0 r88)) (lane j r101) (lane 0 r89)) (lane j r106) (lane 1 r87)) (lane j r111) (lane 1 r88)) (lane j r116) (lane 1 r89)) (lane j r121) (lane 2 r87)) (lane j r126) (lane 2 r88)) (lane j r131) (lane 2 r89)) (lane j r136) (lane 3 r87)) (lane j r141) (lane 3 r88)) (lane j r146) (lane 3 r89))) /\
reg_observes r150 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j r0) (lane j r1) (lane 3 r4)) (lane j r11) (lane 3 r5)) (lane j r16) (lane 3 r6)) (lane j r21) (lane 0 r24)) (lane j r31) (lane 0 r25)) (lane j r36) (lane 0 r26)) (lane j r41) (lane 1 r24)) (lane j r46) (lane 1 r25)) (lane j r51) (lane 1 r26)) (lane j r56) (lane 2 r24)) (lane j r61) (lane 2 r25)) (lane j r66) (lane 2 r26)) (lane j r71) (lane 3 r24)) (lane j r76) (lane 3 r25)) (lane j r81) (lane 3 r26)) (lane j r86) (lane 0 r89)) (lane j r96) (lane 0 r90)) (lane j r101) (lane 0 r91)) (lane j r106) (lane 1 r89)) (lane j r111) (lane 1 r90)) (lane j r116) (lane 1 r91)) (lane j r121) (lane 2 r89)) (lane j r126) (lane 2 r90)) (lane j r131) (lane 2 r91)) (lane j r136) (lane 3 r89)) (lane j r141) (lane 3 r90)) (lane j r146) (lane 3 r91))).
Proof.
intros F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 Hhistory.
unfold merge_width_108 in Hhistory.
destruct Hhistory as (r132 & r133 & r134 & r135 & r137 & r138 & r139 & r140 & r142 & r143 & r144 & r145 & Hhistory).
destruct Hhistory as (Hprevious & HL136 & HF137 & HF138 & HF139 & HF140 & HL141 & HF142 & HF143 & HF144 & HF145 & HL146 & HF147 & HF148 & HF149 & HF150).
rename Hprevious into Hhistory.
unfold merge_width_96 in Hhistory.
destruct Hhistory as (r117 & r118 & r119 & r120 & r122 & r123 & r124 & r125 & r127 & r128 & r129 & r130 & Hhistory).
destruct Hhistory as (Hprevious & HL121 & HF122 & HF123 & HF124 & HF125 & HL126 & HF127 & HF128 & HF129 & HF130 & HL131 & HF132 & HF133 & HF134 & HF135).
rename Hprevious into Hhistory.
unfold merge_width_84 in Hhistory.
destruct Hhistory as (r102 & r103 & r104 & r105 & r107 & r108 & r109 & r110 & r112 & r113 & r114 & r115 & Hhistory).
destruct Hhistory as (Hprevious & HL106 & HF107 & HF108 & HF109 & HF110 & HL111 & HF112 & HF113 & HF114 & HF115 & HL116 & HF117 & HF118 & HF119 & HF120).
rename Hprevious into Hhistory.
unfold merge_width_72 in Hhistory.
destruct Hhistory as (r82 & r83 & r84 & r85 & r92 & r93 & r94 & r95 & r97 & r98 & r99 & r100 & Hhistory).
destruct Hhistory as (Hprevious & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HF92 & HF93 & HF94 & HF95 & HL96 & HF97 & HF98 & HF99 & HF100 & HL101 & HF102 & HF103 & HF104 & HF105).
rename Hprevious into Hhistory.
unfold merge_width_60 in Hhistory.
destruct Hhistory as (r67 & r68 & r69 & r70 & r72 & r73 & r74 & r75 & r77 & r78 & r79 & r80 & Hhistory).
destruct Hhistory as (Hprevious & HL71 & HF72 & HF73 & HF74 & HF75 & HL76 & HF77 & HF78 & HF79 & HF80 & HL81 & HF82 & HF83 & HF84 & HF85).
rename Hprevious into Hhistory.
unfold merge_width_48 in Hhistory.
destruct Hhistory as (r52 & r53 & r54 & r55 & r57 & r58 & r59 & r60 & r62 & r63 & r64 & r65 & Hhistory).
destruct Hhistory as (Hprevious & HL56 & HF57 & HF58 & HF59 & HF60 & HL61 & HF62 & HF63 & HF64 & HF65 & HL66 & HF67 & HF68 & HF69 & HF70).
rename Hprevious into Hhistory.
unfold merge_width_36 in Hhistory.
destruct Hhistory as (r37 & r38 & r39 & r40 & r42 & r43 & r44 & r45 & r47 & r48 & r49 & r50 & Hhistory).
destruct Hhistory as (Hprevious & HL41 & HF42 & HF43 & HF44 & HF45 & HL46 & HF47 & HF48 & HF49 & HF50 & HL51 & HF52 & HF53 & HF54 & HF55).
rename Hprevious into Hhistory.
unfold merge_width_24 in Hhistory.
destruct Hhistory as (r17 & r18 & r19 & r20 & r27 & r28 & r29 & r30 & r32 & r33 & r34 & r35 & Hhistory).
destruct Hhistory as (Hprevious & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HF27 & HF28 & HF29 & HF30 & HL31 & HF32 & HF33 & HF34 & HF35 & HL36 & HF37 & HF38 & HF39 & HF40).
rename Hprevious into Hhistory.
unfold merge_width_12 in Hhistory.
destruct Hhistory as (r0 & r7 & r8 & r9 & r10 & r12 & r13 & r14 & r15 & Hhistory).
destruct Hhistory as (HL0 & HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HF7 & HF8 & HF9 & HF10 & HL11 & HF12 & HF13 & HF14 & HF15 & HL16 & HF17 & HF18 & HF19 & HF20).
pose proof (mix_reg_range _ _ r0 HL0) as HR0.
pose proof (mix_reg_range _ _ r1 HL1) as HR1.
pose proof (mix_reg_range _ _ r2 HL2) as HR2.
pose proof (mix_reg_range _ _ r3 HL3) as HR3.
pose proof (mix_reg_range _ _ r4 HL4) as HR4.
pose proof (mix_reg_range _ _ r5 HL5) as HR5.
pose proof (mix_reg_range _ _ r6 HL6) as HR6.
pose proof (mix_reg_range _ _ r11 HL11) as HR11.
pose proof (mix_reg_range _ _ r16 HL16) as HR16.
pose proof (mix_reg_range _ _ r21 HL21) as HR21.
pose proof (mix_reg_range _ _ r22 HL22) as HR22.
pose proof (mix_reg_range _ _ r23 HL23) as HR23.
pose proof (mix_reg_range _ _ r24 HL24) as HR24.
pose proof (mix_reg_range _ _ r25 HL25) as HR25.
pose proof (mix_reg_range _ _ r26 HL26) as HR26.
pose proof (mix_reg_range _ _ r31 HL31) as HR31.
pose proof (mix_reg_range _ _ r36 HL36) as HR36.
pose proof (mix_reg_range _ _ r41 HL41) as HR41.
pose proof (mix_reg_range _ _ r46 HL46) as HR46.
pose proof (mix_reg_range _ _ r51 HL51) as HR51.
pose proof (mix_reg_range _ _ r56 HL56) as HR56.
pose proof (mix_reg_range _ _ r61 HL61) as HR61.
pose proof (mix_reg_range _ _ r66 HL66) as HR66.
pose proof (mix_reg_range _ _ r71 HL71) as HR71.
pose proof (mix_reg_range _ _ r76 HL76) as HR76.
pose proof (mix_reg_range _ _ r81 HL81) as HR81.
pose proof (mix_reg_range _ _ r86 HL86) as HR86.
pose proof (mix_reg_range _ _ r87 HL87) as HR87.
pose proof (mix_reg_range _ _ r88 HL88) as HR88.
pose proof (mix_reg_range _ _ r89 HL89) as HR89.
pose proof (mix_reg_range _ _ r90 HL90) as HR90.
pose proof (mix_reg_range _ _ r91 HL91) as HR91.
pose proof (mix_reg_range _ _ r96 HL96) as HR96.
pose proof (mix_reg_range _ _ r101 HL101) as HR101.
pose proof (mix_reg_range _ _ r106 HL106) as HR106.
pose proof (mix_reg_range _ _ r111 HL111) as HR111.
pose proof (mix_reg_range _ _ r116 HL116) as HR116.
pose proof (mix_reg_range _ _ r121 HL121) as HR121.
pose proof (mix_reg_range _ _ r126 HL126) as HR126.
pose proof (mix_reg_range _ _ r131 HL131) as HR131.
pose proof (mix_reg_range _ _ r136 HL136) as HR136.
pose proof (mix_reg_range _ _ r141 HL141) as HR141.
pose proof (mix_reg_range _ _ r146 HL146) as HR146.
pose proof (reg_observes_self r0 HR0) as HO0.
pose proof (reg_observes_fma r0 r1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 1 r7 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF7) as HO7.
pose proof (reg_observes_fma r0 r1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 r8 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF8) as HO8.
pose proof (reg_observes_fma r0 r1 r2 3 r9 _ HO0 HR1 HR2 ltac:(lia) HF9) as HO9.
pose proof (reg_observes_fma r0 r1 r4 3 r10 _ HO0 HR1 HR4 ltac:(lia) HF10) as HO10.
pose proof (reg_observes_fma r7 r11 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 1 r12 _ HO7 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF12) as HO12.
pose proof (reg_observes_fma r8 r11 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 1 r13 _ HO8 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF13) as HO13.
pose proof (reg_observes_fma r9 r11 r3 3 r14 _ HO9 HR11 HR3 ltac:(lia) HF14) as HO14.
pose proof (reg_observes_fma r10 r11 r5 3 r15 _ HO10 HR11 HR5 ltac:(lia) HF15) as HO15.
pose proof (reg_observes_fma r12 r16 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 r17 _ HO12 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF17) as HO17.
pose proof (reg_observes_fma r13 r16 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 1 r18 _ HO13 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF18) as HO18.
pose proof (reg_observes_fma r14 r16 r4 3 r19 _ HO14 HR16 HR4 ltac:(lia) HF19) as HO19.
pose proof (reg_observes_fma r15 r16 r6 3 r20 _ HO15 HR16 HR6 ltac:(lia) HF20) as HO20.
pose proof (reg_observes_fma r17 r21 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 2 r27 _ HO17 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF27) as HO27.
pose proof (reg_observes_fma r18 r21 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 r28 _ HO18 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF28) as HO28.
pose proof (reg_observes_fma r19 r21 r22 0 r29 _ HO19 HR21 HR22 ltac:(lia) HF29) as HO29.
pose proof (reg_observes_fma r20 r21 r24 0 r30 _ HO20 HR21 HR24 ltac:(lia) HF30) as HO30.
pose proof (reg_observes_fma r27 r31 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 2 r32 _ HO27 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF32) as HO32.
pose proof (reg_observes_fma r28 r31 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 2 r33 _ HO28 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF33) as HO33.
pose proof (reg_observes_fma r29 r31 r23 0 r34 _ HO29 HR31 HR23 ltac:(lia) HF34) as HO34.
pose proof (reg_observes_fma r30 r31 r25 0 r35 _ HO30 HR31 HR25 ltac:(lia) HF35) as HO35.
pose proof (reg_observes_fma r32 r36 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 r37 _ HO32 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF37) as HO37.
pose proof (reg_observes_fma r33 r36 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 2 r38 _ HO33 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF38) as HO38.
pose proof (reg_observes_fma r34 r36 r24 0 r39 _ HO34 HR36 HR24 ltac:(lia) HF39) as HO39.
pose proof (reg_observes_fma r35 r36 r26 0 r40 _ HO35 HR36 HR26 ltac:(lia) HF40) as HO40.
pose proof (reg_observes_fma r37 r41 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 3 r42 _ HO37 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF42) as HO42.
pose proof (reg_observes_fma r38 r41 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 r43 _ HO38 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF43) as HO43.
pose proof (reg_observes_fma r39 r41 r22 1 r44 _ HO39 HR41 HR22 ltac:(lia) HF44) as HO44.
pose proof (reg_observes_fma r40 r41 r24 1 r45 _ HO40 HR41 HR24 ltac:(lia) HF45) as HO45.
pose proof (reg_observes_fma r42 r46 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 3 r47 _ HO42 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF47) as HO47.
pose proof (reg_observes_fma r43 r46 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 3 r48 _ HO43 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF48) as HO48.
pose proof (reg_observes_fma r44 r46 r23 1 r49 _ HO44 HR46 HR23 ltac:(lia) HF49) as HO49.
pose proof (reg_observes_fma r45 r46 r25 1 r50 _ HO45 HR46 HR25 ltac:(lia) HF50) as HO50.
pose proof (reg_observes_fma r47 r51 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 r52 _ HO47 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF52) as HO52.
pose proof (reg_observes_fma r48 r51 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 3 r53 _ HO48 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF53) as HO53.
pose proof (reg_observes_fma r49 r51 r24 1 r54 _ HO49 HR51 HR24 ltac:(lia) HF54) as HO54.
pose proof (reg_observes_fma r50 r51 r26 1 r55 _ HO50 HR51 HR26 ltac:(lia) HF55) as HO55.
pose proof (reg_observes_fma r52 r56 r2 0 r57 _ HO52 HR56 HR2 ltac:(lia) HF57) as HO57.
pose proof (reg_observes_fma r53 r56 r4 0 r58 _ HO53 HR56 HR4 ltac:(lia) HF58) as HO58.
pose proof (reg_observes_fma r54 r56 r22 2 r59 _ HO54 HR56 HR22 ltac:(lia) HF59) as HO59.
pose proof (reg_observes_fma r55 r56 r24 2 r60 _ HO55 HR56 HR24 ltac:(lia) HF60) as HO60.
pose proof (reg_observes_fma r57 r61 r3 0 r62 _ HO57 HR61 HR3 ltac:(lia) HF62) as HO62.
pose proof (reg_observes_fma r58 r61 r5 0 r63 _ HO58 HR61 HR5 ltac:(lia) HF63) as HO63.
pose proof (reg_observes_fma r59 r61 r23 2 r64 _ HO59 HR61 HR23 ltac:(lia) HF64) as HO64.
pose proof (reg_observes_fma r60 r61 r25 2 r65 _ HO60 HR61 HR25 ltac:(lia) HF65) as HO65.
pose proof (reg_observes_fma r62 r66 r4 0 r67 _ HO62 HR66 HR4 ltac:(lia) HF67) as HO67.
pose proof (reg_observes_fma r63 r66 r6 0 r68 _ HO63 HR66 HR6 ltac:(lia) HF68) as HO68.
pose proof (reg_observes_fma r64 r66 r24 2 r69 _ HO64 HR66 HR24 ltac:(lia) HF69) as HO69.
pose proof (reg_observes_fma r65 r66 r26 2 r70 _ HO65 HR66 HR26 ltac:(lia) HF70) as HO70.
pose proof (reg_observes_fma r67 r71 r2 1 r72 _ HO67 HR71 HR2 ltac:(lia) HF72) as HO72.
pose proof (reg_observes_fma r68 r71 r4 1 r73 _ HO68 HR71 HR4 ltac:(lia) HF73) as HO73.
pose proof (reg_observes_fma r69 r71 r22 3 r74 _ HO69 HR71 HR22 ltac:(lia) HF74) as HO74.
pose proof (reg_observes_fma r70 r71 r24 3 r75 _ HO70 HR71 HR24 ltac:(lia) HF75) as HO75.
pose proof (reg_observes_fma r72 r76 r3 1 r77 _ HO72 HR76 HR3 ltac:(lia) HF77) as HO77.
pose proof (reg_observes_fma r73 r76 r5 1 r78 _ HO73 HR76 HR5 ltac:(lia) HF78) as HO78.
pose proof (reg_observes_fma r74 r76 r23 3 r79 _ HO74 HR76 HR23 ltac:(lia) HF79) as HO79.
pose proof (reg_observes_fma r75 r76 r25 3 r80 _ HO75 HR76 HR25 ltac:(lia) HF80) as HO80.
pose proof (reg_observes_fma r77 r81 r4 1 r82 _ HO77 HR81 HR4 ltac:(lia) HF82) as HO82.
pose proof (reg_observes_fma r78 r81 r6 1 r83 _ HO78 HR81 HR6 ltac:(lia) HF83) as HO83.
pose proof (reg_observes_fma r79 r81 r24 3 r84 _ HO79 HR81 HR24 ltac:(lia) HF84) as HO84.
pose proof (reg_observes_fma r80 r81 r26 3 r85 _ HO80 HR81 HR26 ltac:(lia) HF85) as HO85.
pose proof (reg_observes_fma r82 r86 r2 2 r92 _ HO82 HR86 HR2 ltac:(lia) HF92) as HO92.
pose proof (reg_observes_fma r83 r86 r4 2 r93 _ HO83 HR86 HR4 ltac:(lia) HF93) as HO93.
pose proof (reg_observes_fma r84 r86 r87 0 r94 _ HO84 HR86 HR87 ltac:(lia) HF94) as HO94.
pose proof (reg_observes_fma r85 r86 r89 0 r95 _ HO85 HR86 HR89 ltac:(lia) HF95) as HO95.
pose proof (reg_observes_fma r92 r96 r3 2 r97 _ HO92 HR96 HR3 ltac:(lia) HF97) as HO97.
pose proof (reg_observes_fma r93 r96 r5 2 r98 _ HO93 HR96 HR5 ltac:(lia) HF98) as HO98.
pose proof (reg_observes_fma r94 r96 r88 0 r99 _ HO94 HR96 HR88 ltac:(lia) HF99) as HO99.
pose proof (reg_observes_fma r95 r96 r90 0 r100 _ HO95 HR96 HR90 ltac:(lia) HF100) as HO100.
pose proof (reg_observes_fma r97 r101 r4 2 r102 _ HO97 HR101 HR4 ltac:(lia) HF102) as HO102.
pose proof (reg_observes_fma r98 r101 r6 2 r103 _ HO98 HR101 HR6 ltac:(lia) HF103) as HO103.
pose proof (reg_observes_fma r99 r101 r89 0 r104 _ HO99 HR101 HR89 ltac:(lia) HF104) as HO104.
pose proof (reg_observes_fma r100 r101 r91 0 r105 _ HO100 HR101 HR91 ltac:(lia) HF105) as HO105.
pose proof (reg_observes_fma r102 r106 r2 3 r107 _ HO102 HR106 HR2 ltac:(lia) HF107) as HO107.
pose proof (reg_observes_fma r103 r106 r4 3 r108 _ HO103 HR106 HR4 ltac:(lia) HF108) as HO108.
pose proof (reg_observes_fma r104 r106 r87 1 r109 _ HO104 HR106 HR87 ltac:(lia) HF109) as HO109.
pose proof (reg_observes_fma r105 r106 r89 1 r110 _ HO105 HR106 HR89 ltac:(lia) HF110) as HO110.
pose proof (reg_observes_fma r107 r111 r3 3 r112 _ HO107 HR111 HR3 ltac:(lia) HF112) as HO112.
pose proof (reg_observes_fma r108 r111 r5 3 r113 _ HO108 HR111 HR5 ltac:(lia) HF113) as HO113.
pose proof (reg_observes_fma r109 r111 r88 1 r114 _ HO109 HR111 HR88 ltac:(lia) HF114) as HO114.
pose proof (reg_observes_fma r110 r111 r90 1 r115 _ HO110 HR111 HR90 ltac:(lia) HF115) as HO115.
pose proof (reg_observes_fma r112 r116 r4 3 r117 _ HO112 HR116 HR4 ltac:(lia) HF117) as HO117.
pose proof (reg_observes_fma r113 r116 r6 3 r118 _ HO113 HR116 HR6 ltac:(lia) HF118) as HO118.
pose proof (reg_observes_fma r114 r116 r89 1 r119 _ HO114 HR116 HR89 ltac:(lia) HF119) as HO119.
pose proof (reg_observes_fma r115 r116 r91 1 r120 _ HO115 HR116 HR91 ltac:(lia) HF120) as HO120.
pose proof (reg_observes_fma r117 r121 r22 0 r122 _ HO117 HR121 HR22 ltac:(lia) HF122) as HO122.
pose proof (reg_observes_fma r118 r121 r24 0 r123 _ HO118 HR121 HR24 ltac:(lia) HF123) as HO123.
pose proof (reg_observes_fma r119 r121 r87 2 r124 _ HO119 HR121 HR87 ltac:(lia) HF124) as HO124.
pose proof (reg_observes_fma r120 r121 r89 2 r125 _ HO120 HR121 HR89 ltac:(lia) HF125) as HO125.
pose proof (reg_observes_fma r122 r126 r23 0 r127 _ HO122 HR126 HR23 ltac:(lia) HF127) as HO127.
pose proof (reg_observes_fma r123 r126 r25 0 r128 _ HO123 HR126 HR25 ltac:(lia) HF128) as HO128.
pose proof (reg_observes_fma r124 r126 r88 2 r129 _ HO124 HR126 HR88 ltac:(lia) HF129) as HO129.
pose proof (reg_observes_fma r125 r126 r90 2 r130 _ HO125 HR126 HR90 ltac:(lia) HF130) as HO130.
pose proof (reg_observes_fma r127 r131 r24 0 r132 _ HO127 HR131 HR24 ltac:(lia) HF132) as HO132.
pose proof (reg_observes_fma r128 r131 r26 0 r133 _ HO128 HR131 HR26 ltac:(lia) HF133) as HO133.
pose proof (reg_observes_fma r129 r131 r89 2 r134 _ HO129 HR131 HR89 ltac:(lia) HF134) as HO134.
pose proof (reg_observes_fma r130 r131 r91 2 r135 _ HO130 HR131 HR91 ltac:(lia) HF135) as HO135.
pose proof (reg_observes_fma r132 r136 r22 1 r137 _ HO132 HR136 HR22 ltac:(lia) HF137) as HO137.
pose proof (reg_observes_fma r133 r136 r24 1 r138 _ HO133 HR136 HR24 ltac:(lia) HF138) as HO138.
pose proof (reg_observes_fma r134 r136 r87 3 r139 _ HO134 HR136 HR87 ltac:(lia) HF139) as HO139.
pose proof (reg_observes_fma r135 r136 r89 3 r140 _ HO135 HR136 HR89 ltac:(lia) HF140) as HO140.
pose proof (reg_observes_fma r137 r141 r23 1 r142 _ HO137 HR141 HR23 ltac:(lia) HF142) as HO142.
pose proof (reg_observes_fma r138 r141 r25 1 r143 _ HO138 HR141 HR25 ltac:(lia) HF143) as HO143.
pose proof (reg_observes_fma r139 r141 r88 3 r144 _ HO139 HR141 HR88 ltac:(lia) HF144) as HO144.
pose proof (reg_observes_fma r140 r141 r90 3 r145 _ HO140 HR141 HR90 ltac:(lia) HF145) as HO145.
pose proof (reg_observes_fma r142 r146 r24 1 r147 _ HO142 HR146 HR24 ltac:(lia) HF147) as HO147.
pose proof (reg_observes_fma r143 r146 r26 1 r148 _ HO143 HR146 HR26 ltac:(lia) HF148) as HO148.
pose proof (reg_observes_fma r144 r146 r89 3 r149 _ HO144 HR146 HR89 ltac:(lia) HF149) as HO149.
pose proof (reg_observes_fma r145 r146 r91 3 r150 _ HO145 HR146 HR91 ltac:(lia) HF150) as HO150.
exists r0; exact (conj HL0 (conj HO147 (conj HO148 (conj HO149 HO150)))).
Qed.
Print Assumptions width_history_observe.

Lemma width_history_loads : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146:list Z),
merge_width_108 F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 ->
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+4) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r1) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K+0-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) r2) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K+0-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) r3) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K+0-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) r4) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K+0-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) r5) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K+0-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) r6) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+8) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r11) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+12) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r16) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+16) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r21) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K+16-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) r22) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K+16-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) r23) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K+16-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) r24) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K+16-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) r25) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K+16-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) r26) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+20) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r31) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+24) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r36) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+28) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r41) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+32) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r46) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+36) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r51) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+40) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r56) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+44) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r61) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+48) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r66) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+52) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r71) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+56) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r76) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+60) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r81) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+64) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r86) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K+32-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) r87) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K+32-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) r88) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K+32-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) r89) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K+32-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) r90) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K+32-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) r91) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+68) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r96) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+72) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r101) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+76) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r106) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+80) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r111) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+84) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r116) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+88) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r121) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+92) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r126) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+96) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r131) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+100) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r136) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+104) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r141) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+108) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) r146).
Proof.
intros F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 Hhistory.
unfold merge_width_108 in Hhistory.
destruct Hhistory as (r132 & r133 & r134 & r135 & r137 & r138 & r139 & r140 & r142 & r143 & r144 & r145 & Hhistory).
destruct Hhistory as (Hprevious & HL136 & HF137 & HF138 & HF139 & HF140 & HL141 & HF142 & HF143 & HF144 & HF145 & HL146 & HF147 & HF148 & HF149 & HF150).
rename Hprevious into Hhistory.
unfold merge_width_96 in Hhistory.
destruct Hhistory as (r117 & r118 & r119 & r120 & r122 & r123 & r124 & r125 & r127 & r128 & r129 & r130 & Hhistory).
destruct Hhistory as (Hprevious & HL121 & HF122 & HF123 & HF124 & HF125 & HL126 & HF127 & HF128 & HF129 & HF130 & HL131 & HF132 & HF133 & HF134 & HF135).
rename Hprevious into Hhistory.
unfold merge_width_84 in Hhistory.
destruct Hhistory as (r102 & r103 & r104 & r105 & r107 & r108 & r109 & r110 & r112 & r113 & r114 & r115 & Hhistory).
destruct Hhistory as (Hprevious & HL106 & HF107 & HF108 & HF109 & HF110 & HL111 & HF112 & HF113 & HF114 & HF115 & HL116 & HF117 & HF118 & HF119 & HF120).
rename Hprevious into Hhistory.
unfold merge_width_72 in Hhistory.
destruct Hhistory as (r82 & r83 & r84 & r85 & r92 & r93 & r94 & r95 & r97 & r98 & r99 & r100 & Hhistory).
destruct Hhistory as (Hprevious & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HF92 & HF93 & HF94 & HF95 & HL96 & HF97 & HF98 & HF99 & HF100 & HL101 & HF102 & HF103 & HF104 & HF105).
rename Hprevious into Hhistory.
unfold merge_width_60 in Hhistory.
destruct Hhistory as (r67 & r68 & r69 & r70 & r72 & r73 & r74 & r75 & r77 & r78 & r79 & r80 & Hhistory).
destruct Hhistory as (Hprevious & HL71 & HF72 & HF73 & HF74 & HF75 & HL76 & HF77 & HF78 & HF79 & HF80 & HL81 & HF82 & HF83 & HF84 & HF85).
rename Hprevious into Hhistory.
unfold merge_width_48 in Hhistory.
destruct Hhistory as (r52 & r53 & r54 & r55 & r57 & r58 & r59 & r60 & r62 & r63 & r64 & r65 & Hhistory).
destruct Hhistory as (Hprevious & HL56 & HF57 & HF58 & HF59 & HF60 & HL61 & HF62 & HF63 & HF64 & HF65 & HL66 & HF67 & HF68 & HF69 & HF70).
rename Hprevious into Hhistory.
unfold merge_width_36 in Hhistory.
destruct Hhistory as (r37 & r38 & r39 & r40 & r42 & r43 & r44 & r45 & r47 & r48 & r49 & r50 & Hhistory).
destruct Hhistory as (Hprevious & HL41 & HF42 & HF43 & HF44 & HF45 & HL46 & HF47 & HF48 & HF49 & HF50 & HL51 & HF52 & HF53 & HF54 & HF55).
rename Hprevious into Hhistory.
unfold merge_width_24 in Hhistory.
destruct Hhistory as (r17 & r18 & r19 & r20 & r27 & r28 & r29 & r30 & r32 & r33 & r34 & r35 & Hhistory).
destruct Hhistory as (Hprevious & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HF27 & HF28 & HF29 & HF30 & HL31 & HF32 & HF33 & HF34 & HF35 & HL36 & HF37 & HF38 & HF39 & HF40).
rename Hprevious into Hhistory.
unfold merge_width_12 in Hhistory.
destruct Hhistory as (r0 & r7 & r8 & r9 & r10 & r12 & r13 & r14 & r15 & Hhistory).
destruct Hhistory as (HL0 & HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HF7 & HF8 & HF9 & HF10 & HL11 & HF12 & HF13 & HF14 & HF15 & HL16 & HF17 & HF18 & HF19 & HF20).
exact (conj HL1 (conj HL2 (conj HL3 (conj HL4 (conj HL5 (conj HL6 (conj HL11 (conj HL16 (conj HL21 (conj HL22 (conj HL23 (conj HL24 (conj HL25 (conj HL26 (conj HL31 (conj HL36 (conj HL41 (conj HL46 (conj HL51 (conj HL56 (conj HL61 (conj HL66 (conj HL71 (conj HL76 (conj HL81 (conj HL86 (conj HL87 (conj HL88 (conj HL89 (conj HL90 (conj HL91 (conj HL96 (conj HL101 (conj HL106 (conj HL111 (conj HL116 (conj HL121 (conj HL126 (conj HL131 (conj HL136 (conj HL141 HL146))))))))))))))))))))))))))))))))))))))))).
Qed.
Print Assumptions width_history_loads.
