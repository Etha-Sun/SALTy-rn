(* Preserve the exact conditional public leaf reads of the tail history. *)
From Coq Require Import ZArith List Reals.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeTail.
Local Open Scope Z_scope.
Lemma tail_history_leaves : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+4) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t1) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) t2) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) t3) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) t4) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) t5) /\
(n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4+0) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) t6) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+8) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t11) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+12) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t16) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+16) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t21) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) t22 else t22 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) t23 else t23 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) t24 else t24 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) t25 else t25 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <=? (N-K)) then n_vld1q_f32_mix_rel (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4+4) (some_all (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) t26 else t26 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+20) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t31) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+24) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t36) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+28) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t41) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+32) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t46) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+36) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t51) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+40) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t56) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+44) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t61) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+48) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t66) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+52) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t71) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+56) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t76) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+60) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t81) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+64) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t86) /\
((if (2 <? (N-K)) then t87 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t87 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t88 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t88 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t89 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t89 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t90 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t90 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
((if (2 <? (N-K)) then t91 = n_vld1q_lane_f32 (win_get (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4))) ÷ 4+8) 1 (snapshot F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3))) (n_vmovq_n_f32 (fp32_of_real (0.0%R))) 0 else t91 = (n_vmovq_n_f32 (fp32_of_real (0.0%R))))) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+68) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t96) /\
(n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+72) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t101).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HH.
unfold merge_tail_6 in HH;destruct HH as (t102 & t103 & t106 & t107 & t108 & t109 & t110 & t111 & t112 & t113 & t114 & t115 & t116 & t117 & t118 & t119 & t120 & t121 & t122 & t123 & t124 & t125 & t126 & t127 & t128 & t129 & t130 & HH);destruct HH as (HP & HL106 & HF107 & HF108 & HL109 & HF110 & HF111 & HL112 & HF113 & HF114 & HL115 & HF116 & HF117 & HL118 & HF119 & HF120 & HL121 & HF122 & HF123 & HL124 & HF125 & HF126 & HL127 & HF128 & HF129 & HL130 & HF131 & HF132).
rename HP into HH.
unfold merge_tail_5 in HH;destruct HH as (t67 & t68 & t69 & t70 & t72 & t73 & t74 & t75 & t77 & t78 & t79 & t80 & t82 & t83 & t84 & t85 & t92 & t93 & t94 & t95 & t97 & t98 & t99 & t100 & HH);destruct HH as (HP & HL71 & HF72 & HF73 & HF74 & HF75 & HL76 & HF77 & HF78 & HF79 & HF80 & HL81 & HF82 & HF83 & HF84 & HF85 & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HF92 & HF93 & HF94 & HF95 & HL96 & HF97 & HF98 & HF99 & HF100 & HL101 & HF102 & HF103 & HF104 & HF105).
rename HP into HH.
unfold merge_tail_4 in HH;destruct HH as (t52 & t53 & t54 & t55 & t57 & t58 & t59 & t60 & t62 & t63 & t64 & t65 & HH);destruct HH as (HP & HL56 & HF57 & HF58 & HF59 & HF60 & HL61 & HF62 & HF63 & HF64 & HF65 & HL66 & HF67 & HF68 & HF69 & HF70).
rename HP into HH.
unfold merge_tail_3 in HH;destruct HH as (t37 & t38 & t39 & t40 & t42 & t43 & t44 & t45 & t47 & t48 & t49 & t50 & HH);destruct HH as (HP & HL41 & HF42 & HF43 & HF44 & HF45 & HL46 & HF47 & HF48 & HF49 & HF50 & HL51 & HF52 & HF53 & HF54 & HF55).
rename HP into HH.
unfold merge_tail_2 in HH;destruct HH as (t17 & t18 & t19 & t20 & t27 & t28 & t29 & t30 & t32 & t33 & t34 & t35 & HH);destruct HH as (HP & HF27 & HF28 & HF29 & HF30 & HL31 & HF32 & HF33 & HF34 & HF35 & HL36 & HF37 & HF38 & HF39 & HF40).
rename HP into HH.
unfold merge_tail_1 in HH;destruct HH as (t0 & t7 & t8 & t9 & t10 & t12 & t13 & t14 & t15 & HH);destruct HH as (HL0 & HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HF7 & HF8 & HF9 & HF10 & HL11 & HF12 & HF13 & HF14 & HF15 & HL16 & HF17 & HF18 & HF19 & HF20 & HL21 & HL22 & HL23 & HL24 & HL25 & HL26).
exact (conj HL1 (conj HL2 (conj HL3 (conj HL4 (conj HL5 (conj HL6 (conj HL11 (conj HL16 (conj HL21 (conj HL22 (conj HL23 (conj HL24 (conj HL25 (conj HL26 (conj HL31 (conj HL36 (conj HL41 (conj HL46 (conj HL51 (conj HL56 (conj HL61 (conj HL66 (conj HL71 (conj HL76 (conj HL81 (conj HL86 (conj HL87 (conj HL88 (conj HL89 (conj HL90 (conj HL91 (conj HL96 HL101)))))))))))))))))))))))))))))))).
Qed.
Print Assumptions tail_history_leaves.
