(* Exact carry vectors exposed by the final five full reads. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeWidth.
From C04Actual Require Import SnapshotFacts ArithmeticTactics.
From C04Next Require Import WidthHistoryObservation.
Local Open Scope Z_scope.
Lemma width_history_next_carry : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146:list Z),
0<=K -> K+4<=N -> merge_width_108 F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 ->
r87=width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) (K+4) /\
r88=width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) (K+4) /\
r89=width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) (K+4) /\
r90=width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) (K+4) /\
r91=width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) (K+4).
Proof.
intros F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 HK HN HH.
pose proof (width_history_loads F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 HH) as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HL11 & HL16 & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HL31 & HL36 & HL41 & HL46 & HL51 & HL56 & HL61 & HL66 & HL71 & HL76 & HL81 & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HL96 & HL101 & HL106 & HL111 & HL116 & HL121 & HL126 & HL131 & HL136 & HL141 & HL146).
split;[|split;[|split;[|split]]].
- rewrite width_carry_step by lia.
 repeat rewrite Z.quot_div_nonneg in HL87 by lia.
 replace (((row_base Input Zero H N (2*Y-Top+0))+12*K+32-(row_base Input Zero H N (2*Y-Top+0)))/4) with (3*K+8) in HL87 by scalar_arithmetic.
 apply (ld1q_f32_mix_implies_old (3*K+8) (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3)) r87);[lia|rewrite Zlength_snapshot;lia|exact HL87].
- rewrite width_carry_step by lia.
 repeat rewrite Z.quot_div_nonneg in HL88 by lia.
 replace (((row_base Input Zero H N (2*Y-Top+1))+12*K+32-(row_base Input Zero H N (2*Y-Top+1)))/4) with (3*K+8) in HL88 by scalar_arithmetic.
 apply (ld1q_f32_mix_implies_old (3*K+8) (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3)) r88);[lia|rewrite Zlength_snapshot;lia|exact HL88].
- rewrite width_carry_step by lia.
 repeat rewrite Z.quot_div_nonneg in HL89 by lia.
 replace (((row_base Input Zero H N (2*Y-Top+2))+12*K+32-(row_base Input Zero H N (2*Y-Top+2)))/4) with (3*K+8) in HL89 by scalar_arithmetic.
 apply (ld1q_f32_mix_implies_old (3*K+8) (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3)) r89);[lia|rewrite Zlength_snapshot;lia|exact HL89].
- rewrite width_carry_step by lia.
 repeat rewrite Z.quot_div_nonneg in HL90 by lia.
 replace (((row_base Input Zero H N (2*Y-Top+3))+12*K+32-(row_base Input Zero H N (2*Y-Top+3)))/4) with (3*K+8) in HL90 by scalar_arithmetic.
 apply (ld1q_f32_mix_implies_old (3*K+8) (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3)) r90);[lia|rewrite Zlength_snapshot;lia|exact HL90].
- rewrite width_carry_step by lia.
 repeat rewrite Z.quot_div_nonneg in HL91 by lia.
 replace (((row_base Input Zero H N (2*Y-Top+4))+12*K+32-(row_base Input Zero H N (2*Y-Top+4)))/4) with (3*K+8) in HL91 by scalar_arithmetic.
 apply (ld1q_f32_mix_implies_old (3*K+8) (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3)) r91);[lia|rewrite Zlength_snapshot;lia|exact HL91].
Qed.
Print Assumptions width_history_next_carry.
