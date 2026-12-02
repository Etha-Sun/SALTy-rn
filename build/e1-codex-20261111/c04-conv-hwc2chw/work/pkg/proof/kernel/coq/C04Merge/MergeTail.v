From Coq Require Import Reals.
(* Exact relational histories for annotation-only cutpoints. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
Local Open Scope Z_scope.
Definition merge_tail_1 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t17 t18 t19 t20 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26:list Z) : Prop :=
exists t0 t7 t8 t9 t10 t12 t13 t14 t15,
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+0) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t0) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+4) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t1) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) t2) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) t3) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) t4) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) t5) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) t6) /\
(n_vfmaq_laneq_f32_rel t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 1 t7) /\
(n_vfmaq_laneq_f32_rel t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t8) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t0 t1 t2 3 t9 else t9 = t0)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t0 t1 t4 3 t10 else t10 = t0)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+8) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t11) /\
(n_vfmaq_laneq_f32_rel t7 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 1 t12) /\
(n_vfmaq_laneq_f32_rel t8 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 1 t13) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t9 t11 t3 3 t14 else t14 = t9)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t10 t11 t5 3 t15 else t15 = t10)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+12) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t16) /\
(n_vfmaq_laneq_f32_rel t12 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t17) /\
(n_vfmaq_laneq_f32_rel t13 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 1 t18) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t14 t16 t4 3 t19 else t19 = t14)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t15 t16 t6 3 t20 else t20 = t15)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+16) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t21) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) t22 else t22 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) t23 else t23 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) t24 else t24 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) t25 else t25 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) t26 else t26 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))).

Definition merge_tail_2 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t37 t38 t39 t40 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36:list Z) : Prop :=
exists t17 t18 t19 t20 t27 t28 t29 t30 t32 t33 t34 t35,
(merge_tail_1 F Input Zero Weights H N Top Cn Y B K t17 t18 t19 t20 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26) /\
(n_vfmaq_laneq_f32_rel t17 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 2 t27) /\
(n_vfmaq_laneq_f32_rel t18 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t28) /\
(n_vfmaq_laneq_f32_rel t19 t21 t22 0 t29) /\
(n_vfmaq_laneq_f32_rel t20 t21 t24 0 t30) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+20) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t31) /\
(n_vfmaq_laneq_f32_rel t27 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 2 t32) /\
(n_vfmaq_laneq_f32_rel t28 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 2 t33) /\
(n_vfmaq_laneq_f32_rel t29 t31 t23 0 t34) /\
(n_vfmaq_laneq_f32_rel t30 t31 t25 0 t35) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+24) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t36) /\
(n_vfmaq_laneq_f32_rel t32 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t37) /\
(n_vfmaq_laneq_f32_rel t33 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 2 t38) /\
(n_vfmaq_laneq_f32_rel t34 t36 t24 0 t39) /\
(n_vfmaq_laneq_f32_rel t35 t36 t26 0 t40).

Definition merge_tail_3 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t52 t53 t54 t55 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51:list Z) : Prop :=
exists t37 t38 t39 t40 t42 t43 t44 t45 t47 t48 t49 t50,
(merge_tail_2 F Input Zero Weights H N Top Cn Y B K t37 t38 t39 t40 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+28) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t41) /\
(n_vfmaq_laneq_f32_rel t37 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 3 t42) /\
(n_vfmaq_laneq_f32_rel t38 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t43) /\
(n_vfmaq_laneq_f32_rel t39 t41 t22 1 t44) /\
(n_vfmaq_laneq_f32_rel t40 t41 t24 1 t45) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+32) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t46) /\
(n_vfmaq_laneq_f32_rel t42 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 3 t47) /\
(n_vfmaq_laneq_f32_rel t43 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 3 t48) /\
(n_vfmaq_laneq_f32_rel t44 t46 t23 1 t49) /\
(n_vfmaq_laneq_f32_rel t45 t46 t25 1 t50) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+36) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t51) /\
(n_vfmaq_laneq_f32_rel t47 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t52) /\
(n_vfmaq_laneq_f32_rel t48 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 3 t53) /\
(n_vfmaq_laneq_f32_rel t49 t51 t24 1 t54) /\
(n_vfmaq_laneq_f32_rel t50 t51 t26 1 t55).

Definition merge_tail_4 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t67 t68 t69 t70 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66:list Z) : Prop :=
exists t52 t53 t54 t55 t57 t58 t59 t60 t62 t63 t64 t65,
(merge_tail_3 F Input Zero Weights H N Top Cn Y B K t52 t53 t54 t55 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+40) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t56) /\
(n_vfmaq_laneq_f32_rel t52 t56 t2 0 t57) /\
(n_vfmaq_laneq_f32_rel t53 t56 t4 0 t58) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t54 t56 t22 2 t59 else t59 = t54)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t55 t56 t24 2 t60 else t60 = t55)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+44) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t61) /\
(n_vfmaq_laneq_f32_rel t57 t61 t3 0 t62) /\
(n_vfmaq_laneq_f32_rel t58 t61 t5 0 t63) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t59 t61 t23 2 t64 else t64 = t59)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t60 t61 t25 2 t65 else t65 = t60)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+48) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t66) /\
(n_vfmaq_laneq_f32_rel t62 t66 t4 0 t67) /\
(n_vfmaq_laneq_f32_rel t63 t66 t6 0 t68) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t64 t66 t24 2 t69 else t69 = t64)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t65 t66 t26 2 t70 else t70 = t65)).

Definition merge_tail_5 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t102 t103 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z) : Prop :=
exists t67 t68 t69 t70 t72 t73 t74 t75 t77 t78 t79 t80 t82 t83 t84 t85 t92 t93 t94 t95 t97 t98 t99 t100,
(merge_tail_4 F Input Zero Weights H N Top Cn Y B K t67 t68 t69 t70 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+52) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t71) /\
(n_vfmaq_laneq_f32_rel t67 t71 t2 1 t72) /\
(n_vfmaq_laneq_f32_rel t68 t71 t4 1 t73) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t69 t71 t22 3 t74 else t74 = t69)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t70 t71 t24 3 t75 else t75 = t70)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+56) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t76) /\
(n_vfmaq_laneq_f32_rel t72 t76 t3 1 t77) /\
(n_vfmaq_laneq_f32_rel t73 t76 t5 1 t78) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t74 t76 t23 3 t79 else t79 = t74)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t75 t76 t25 3 t80 else t80 = t75)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+60) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t81) /\
(n_vfmaq_laneq_f32_rel t77 t81 t4 1 t82) /\
(n_vfmaq_laneq_f32_rel t78 t81 t6 1 t83) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t79 t81 t24 3 t84 else t84 = t79)) /\
((if (2 <? (N-K)) then n_vfmaq_laneq_f32_rel t80 t81 t26 3 t85 else t85 = t80)) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+64) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t86) /\
((if (2 <? (N-K)) then t87 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t87 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t88 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t88 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t89 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t89 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t90 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t90 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t91 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t91 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
(n_vfmaq_laneq_f32_rel t82 t86 t2 2 t92) /\
(n_vfmaq_laneq_f32_rel t83 t86 t4 2 t93) /\
(n_vfmaq_laneq_f32_rel t84 t86 t87 0 t94) /\
(n_vfmaq_laneq_f32_rel t85 t86 t89 0 t95) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+68) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t96) /\
(n_vfmaq_laneq_f32_rel t92 t96 t3 2 t97) /\
(n_vfmaq_laneq_f32_rel t93 t96 t5 2 t98) /\
(n_vfmaq_laneq_f32_rel t94 t96 t88 0 t99) /\
(n_vfmaq_laneq_f32_rel t95 t96 t90 0 t100) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+72) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t101) /\
(n_vfmaq_laneq_f32_rel t97 t101 t4 2 t102) /\
(n_vfmaq_laneq_f32_rel t98 t101 t6 2 t103) /\
(n_vfmaq_laneq_f32_rel t99 t101 t89 0 t104) /\
(n_vfmaq_laneq_f32_rel t100 t101 t91 0 t105).

Definition merge_tail_6 (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z) : Prop :=
exists t102 t103 t106 t107 t108 t109 t110 t111 t112 t113 t114 t115 t116 t117 t118 t119 t120 t121 t122 t123 t124 t125 t126 t127 t128 t129 t130,
(merge_tail_5 F Input Zero Weights H N Top Cn Y B K t102 t103 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+76) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t106 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t102 t106 t2 3 t107 else t107 = t102)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t103 t106 t4 3 t108 else t108 = t103)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+80) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t109 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t107 t109 t3 3 t110 else t110 = t107)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t108 t109 t5 3 t111 else t111 = t108)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+84) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t112 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t110 t112 t4 3 t113 else t113 = t110)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t111 t112 t6 3 t114 else t114 = t111)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+88) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t115 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t113 t115 t22 0 t116 else t116 = t113)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t114 t115 t24 0 t117 else t117 = t114)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+92) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t118 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t116 t118 t23 0 t119 else t119 = t116)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t117 t118 t25 0 t120 else t120 = t117)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+96) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t121 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t119 t121 t24 0 t122 else t122 = t119)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t120 t121 t26 0 t123 else t123 = t120)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+100) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t124 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t122 t124 t22 1 t125 else t125 = t122)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t123 t124 t24 1 t126 else t126 = t123)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+104) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t127 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t125 t127 t23 1 t128 else t128 = t125)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t126 t127 t25 1 t129 else t129 = t126)) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+108) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t130 else True)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t128 t130 t24 1 t131 else t131 = t128)) /\
((if (2 <=? (N-K)) then n_vfmaq_laneq_f32_rel t129 t130 t26 1 t132 else t132 = t129)).
