(* Observe each actual conditional FMA history without changing contracts. *)
From Coq Require Import ZArith List Bool Lia Reals.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeTail.
From C04Actual Require Import LaneFacts RegisterObservation.
From C04Next Require Import WidthHistoryObservation.
Local Open Scope Z_scope.
Local Opaque nl_fma n_vld1q_f32_mix_rel n_vfmaq_laneq_f32_rel.
Lemma lane_load_range : forall W X ln,reg_range X ->reg_range(n_vld1q_lane_f32 W X ln).
Proof. intros W X ln HX j Hj;unfold lane,n_vld1q_lane_f32;rewrite Znth_ngen by lia;destruct (j=?ln);[apply bits32_range|apply HX;assumption]. Qed.
Lemma tail_history_observe_1 : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
N-K=1 -> merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
exists t0:list Z, (n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+0) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t0) /\
reg_observes t131 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4))) /\
reg_observes t132 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6))) /\
reg_observes t104 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)) (lane j t86) (lane 0 t87)) (lane j t96) (lane 0 t88)) (lane j t101) (lane 0 t89))) /\
reg_observes t105 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)) (lane j t86) (lane 0 t89)) (lane j t96) (lane 0 t90)) (lane j t101) (lane 0 t91))).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 Hrem HH.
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
assert (HG:(2<?N-K)=false) by (apply Z.ltb_ge;lia).
assert (HE:(2<=?N-K)=false) by (apply Z.leb_gt;lia).
rewrite ?HG,?HE in *.
pose proof (mix_reg_range _ _ t0 HL0) as HR0.
pose proof (mix_reg_range _ _ t1 HL1) as HR1.
pose proof (mix_reg_range _ _ t2 HL2) as HR2.
pose proof (mix_reg_range _ _ t3 HL3) as HR3.
pose proof (mix_reg_range _ _ t4 HL4) as HR4.
pose proof (mix_reg_range _ _ t5 HL5) as HR5.
pose proof (mix_reg_range _ _ t6 HL6) as HR6.
pose proof (mix_reg_range _ _ t11 HL11) as HR11.
pose proof (mix_reg_range _ _ t16 HL16) as HR16.
pose proof (mix_reg_range _ _ t21 HL21) as HR21.
assert (HR22:reg_range t22) by (rewrite HL22;apply mov_reg_range).
assert (HR23:reg_range t23) by (rewrite HL23;apply mov_reg_range).
assert (HR24:reg_range t24) by (rewrite HL24;apply mov_reg_range).
assert (HR25:reg_range t25) by (rewrite HL25;apply mov_reg_range).
assert (HR26:reg_range t26) by (rewrite HL26;apply mov_reg_range).
pose proof (mix_reg_range _ _ t31 HL31) as HR31.
pose proof (mix_reg_range _ _ t36 HL36) as HR36.
pose proof (mix_reg_range _ _ t41 HL41) as HR41.
pose proof (mix_reg_range _ _ t46 HL46) as HR46.
pose proof (mix_reg_range _ _ t51 HL51) as HR51.
pose proof (mix_reg_range _ _ t56 HL56) as HR56.
pose proof (mix_reg_range _ _ t61 HL61) as HR61.
pose proof (mix_reg_range _ _ t66 HL66) as HR66.
pose proof (mix_reg_range _ _ t71 HL71) as HR71.
pose proof (mix_reg_range _ _ t76 HL76) as HR76.
pose proof (mix_reg_range _ _ t81 HL81) as HR81.
pose proof (mix_reg_range _ _ t86 HL86) as HR86.
assert (HR87:reg_range t87) by (rewrite HL87;apply mov_reg_range).
assert (HR88:reg_range t88) by (rewrite HL88;apply mov_reg_range).
assert (HR89:reg_range t89) by (rewrite HL89;apply mov_reg_range).
assert (HR90:reg_range t90) by (rewrite HL90;apply mov_reg_range).
assert (HR91:reg_range t91) by (rewrite HL91;apply mov_reg_range).
pose proof (mix_reg_range _ _ t96 HL96) as HR96.
pose proof (mix_reg_range _ _ t101 HL101) as HR101.
pose proof (reg_observes_self t0 HR0) as HO0.
pose proof (reg_observes_fma t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 1 t7 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF7) as HO7.
pose proof (reg_observes_fma t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t8 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF8) as HO8.
assert (HO9:reg_observes t9 (fun j=>(lane j t0))) by (rewrite HF9;exact HO0).
assert (HO10:reg_observes t10 (fun j=>(lane j t0))) by (rewrite HF10;exact HO0).
pose proof (reg_observes_fma t7 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 1 t12 _ HO7 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF12) as HO12.
pose proof (reg_observes_fma t8 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 1 t13 _ HO8 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF13) as HO13.
assert (HO14:reg_observes t14 (fun j=>(lane j t0))) by (rewrite HF14;exact HO9).
assert (HO15:reg_observes t15 (fun j=>(lane j t0))) by (rewrite HF15;exact HO10).
pose proof (reg_observes_fma t12 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t17 _ HO12 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF17) as HO17.
pose proof (reg_observes_fma t13 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 1 t18 _ HO13 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF18) as HO18.
assert (HO19:reg_observes t19 (fun j=>(lane j t0))) by (rewrite HF19;exact HO14).
assert (HO20:reg_observes t20 (fun j=>(lane j t0))) by (rewrite HF20;exact HO15).
pose proof (reg_observes_fma t17 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 2 t27 _ HO17 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF27) as HO27.
pose proof (reg_observes_fma t18 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t28 _ HO18 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF28) as HO28.
pose proof (reg_observes_fma t19 t21 t22 0 t29 _ HO19 HR21 HR22 ltac:(lia) HF29) as HO29.
pose proof (reg_observes_fma t20 t21 t24 0 t30 _ HO20 HR21 HR24 ltac:(lia) HF30) as HO30.
pose proof (reg_observes_fma t27 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 2 t32 _ HO27 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF32) as HO32.
pose proof (reg_observes_fma t28 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 2 t33 _ HO28 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF33) as HO33.
pose proof (reg_observes_fma t29 t31 t23 0 t34 _ HO29 HR31 HR23 ltac:(lia) HF34) as HO34.
pose proof (reg_observes_fma t30 t31 t25 0 t35 _ HO30 HR31 HR25 ltac:(lia) HF35) as HO35.
pose proof (reg_observes_fma t32 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t37 _ HO32 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF37) as HO37.
pose proof (reg_observes_fma t33 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 2 t38 _ HO33 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF38) as HO38.
pose proof (reg_observes_fma t34 t36 t24 0 t39 _ HO34 HR36 HR24 ltac:(lia) HF39) as HO39.
pose proof (reg_observes_fma t35 t36 t26 0 t40 _ HO35 HR36 HR26 ltac:(lia) HF40) as HO40.
pose proof (reg_observes_fma t37 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 3 t42 _ HO37 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF42) as HO42.
pose proof (reg_observes_fma t38 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t43 _ HO38 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF43) as HO43.
pose proof (reg_observes_fma t39 t41 t22 1 t44 _ HO39 HR41 HR22 ltac:(lia) HF44) as HO44.
pose proof (reg_observes_fma t40 t41 t24 1 t45 _ HO40 HR41 HR24 ltac:(lia) HF45) as HO45.
pose proof (reg_observes_fma t42 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 3 t47 _ HO42 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF47) as HO47.
pose proof (reg_observes_fma t43 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 3 t48 _ HO43 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF48) as HO48.
pose proof (reg_observes_fma t44 t46 t23 1 t49 _ HO44 HR46 HR23 ltac:(lia) HF49) as HO49.
pose proof (reg_observes_fma t45 t46 t25 1 t50 _ HO45 HR46 HR25 ltac:(lia) HF50) as HO50.
pose proof (reg_observes_fma t47 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t52 _ HO47 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF52) as HO52.
pose proof (reg_observes_fma t48 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 3 t53 _ HO48 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF53) as HO53.
pose proof (reg_observes_fma t49 t51 t24 1 t54 _ HO49 HR51 HR24 ltac:(lia) HF54) as HO54.
pose proof (reg_observes_fma t50 t51 t26 1 t55 _ HO50 HR51 HR26 ltac:(lia) HF55) as HO55.
pose proof (reg_observes_fma t52 t56 t2 0 t57 _ HO52 HR56 HR2 ltac:(lia) HF57) as HO57.
pose proof (reg_observes_fma t53 t56 t4 0 t58 _ HO53 HR56 HR4 ltac:(lia) HF58) as HO58.
assert (HO59:reg_observes t59 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF59;exact HO54).
assert (HO60:reg_observes t60 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF60;exact HO55).
pose proof (reg_observes_fma t57 t61 t3 0 t62 _ HO57 HR61 HR3 ltac:(lia) HF62) as HO62.
pose proof (reg_observes_fma t58 t61 t5 0 t63 _ HO58 HR61 HR5 ltac:(lia) HF63) as HO63.
assert (HO64:reg_observes t64 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF64;exact HO59).
assert (HO65:reg_observes t65 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF65;exact HO60).
pose proof (reg_observes_fma t62 t66 t4 0 t67 _ HO62 HR66 HR4 ltac:(lia) HF67) as HO67.
pose proof (reg_observes_fma t63 t66 t6 0 t68 _ HO63 HR66 HR6 ltac:(lia) HF68) as HO68.
assert (HO69:reg_observes t69 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF69;exact HO64).
assert (HO70:reg_observes t70 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF70;exact HO65).
pose proof (reg_observes_fma t67 t71 t2 1 t72 _ HO67 HR71 HR2 ltac:(lia) HF72) as HO72.
pose proof (reg_observes_fma t68 t71 t4 1 t73 _ HO68 HR71 HR4 ltac:(lia) HF73) as HO73.
assert (HO74:reg_observes t74 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF74;exact HO69).
assert (HO75:reg_observes t75 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF75;exact HO70).
pose proof (reg_observes_fma t72 t76 t3 1 t77 _ HO72 HR76 HR3 ltac:(lia) HF77) as HO77.
pose proof (reg_observes_fma t73 t76 t5 1 t78 _ HO73 HR76 HR5 ltac:(lia) HF78) as HO78.
assert (HO79:reg_observes t79 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF79;exact HO74).
assert (HO80:reg_observes t80 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF80;exact HO75).
pose proof (reg_observes_fma t77 t81 t4 1 t82 _ HO77 HR81 HR4 ltac:(lia) HF82) as HO82.
pose proof (reg_observes_fma t78 t81 t6 1 t83 _ HO78 HR81 HR6 ltac:(lia) HF83) as HO83.
assert (HO84:reg_observes t84 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF84;exact HO79).
assert (HO85:reg_observes t85 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF85;exact HO80).
pose proof (reg_observes_fma t82 t86 t2 2 t92 _ HO82 HR86 HR2 ltac:(lia) HF92) as HO92.
pose proof (reg_observes_fma t83 t86 t4 2 t93 _ HO83 HR86 HR4 ltac:(lia) HF93) as HO93.
pose proof (reg_observes_fma t84 t86 t87 0 t94 _ HO84 HR86 HR87 ltac:(lia) HF94) as HO94.
pose proof (reg_observes_fma t85 t86 t89 0 t95 _ HO85 HR86 HR89 ltac:(lia) HF95) as HO95.
pose proof (reg_observes_fma t92 t96 t3 2 t97 _ HO92 HR96 HR3 ltac:(lia) HF97) as HO97.
pose proof (reg_observes_fma t93 t96 t5 2 t98 _ HO93 HR96 HR5 ltac:(lia) HF98) as HO98.
pose proof (reg_observes_fma t94 t96 t88 0 t99 _ HO94 HR96 HR88 ltac:(lia) HF99) as HO99.
pose proof (reg_observes_fma t95 t96 t90 0 t100 _ HO95 HR96 HR90 ltac:(lia) HF100) as HO100.
pose proof (reg_observes_fma t97 t101 t4 2 t102 _ HO97 HR101 HR4 ltac:(lia) HF102) as HO102.
pose proof (reg_observes_fma t98 t101 t6 2 t103 _ HO98 HR101 HR6 ltac:(lia) HF103) as HO103.
pose proof (reg_observes_fma t99 t101 t89 0 t104 _ HO99 HR101 HR89 ltac:(lia) HF104) as HO104.
pose proof (reg_observes_fma t100 t101 t91 0 t105 _ HO100 HR101 HR91 ltac:(lia) HF105) as HO105.
assert (HO107:reg_observes t107 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF107;exact HO102).
assert (HO108:reg_observes t108 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF108;exact HO103).
assert (HO110:reg_observes t110 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF110;exact HO107).
assert (HO111:reg_observes t111 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF111;exact HO108).
assert (HO113:reg_observes t113 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF113;exact HO110).
assert (HO114:reg_observes t114 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF114;exact HO111).
assert (HO116:reg_observes t116 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF116;exact HO113).
assert (HO117:reg_observes t117 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF117;exact HO114).
assert (HO119:reg_observes t119 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF119;exact HO116).
assert (HO120:reg_observes t120 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF120;exact HO117).
assert (HO122:reg_observes t122 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF122;exact HO119).
assert (HO123:reg_observes t123 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF123;exact HO120).
assert (HO125:reg_observes t125 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF125;exact HO122).
assert (HO126:reg_observes t126 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF126;exact HO123).
assert (HO128:reg_observes t128 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF128;exact HO125).
assert (HO129:reg_observes t129 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF129;exact HO126).
assert (HO131:reg_observes t131 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)))) by (rewrite HF131;exact HO128).
assert (HO132:reg_observes t132 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)))) by (rewrite HF132;exact HO129).
exists t0;exact (conj HL0 (conj HO131 (conj HO132 (conj HO104 HO105)))).
Qed.
Print Assumptions tail_history_observe_1.
Lemma tail_history_observe_2 : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
N-K=2 -> merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
exists t0 t106 t109 t112 t115 t118 t121 t124 t127 t130:list Z, (n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+0) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t0) /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+76) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t106 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+80) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t109 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+84) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t112 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+88) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t115 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+92) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t118 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+96) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t121 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+100) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t124 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+104) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t127 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+108) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t130 /\
reg_observes t131 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)) (lane j t106) (lane 3 t2)) (lane j t109) (lane 3 t3)) (lane j t112) (lane 3 t4)) (lane j t115) (lane 0 t22)) (lane j t118) (lane 0 t23)) (lane j t121) (lane 0 t24)) (lane j t124) (lane 1 t22)) (lane j t127) (lane 1 t23)) (lane j t130) (lane 1 t24))) /\
reg_observes t132 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)) (lane j t106) (lane 3 t4)) (lane j t109) (lane 3 t5)) (lane j t112) (lane 3 t6)) (lane j t115) (lane 0 t24)) (lane j t118) (lane 0 t25)) (lane j t121) (lane 0 t26)) (lane j t124) (lane 1 t24)) (lane j t127) (lane 1 t25)) (lane j t130) (lane 1 t26))) /\
reg_observes t104 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)) (lane j t86) (lane 0 t87)) (lane j t96) (lane 0 t88)) (lane j t101) (lane 0 t89))) /\
reg_observes t105 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)) (lane j t86) (lane 0 t89)) (lane j t96) (lane 0 t90)) (lane j t101) (lane 0 t91))).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 Hrem HH.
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
assert (HG:(2<?N-K)=false) by (apply Z.ltb_ge;lia).
assert (HE:(2<=?N-K)=true) by (apply Z.leb_le;lia).
rewrite ?HG,?HE in *.
pose proof (mix_reg_range _ _ t0 HL0) as HR0.
pose proof (mix_reg_range _ _ t1 HL1) as HR1.
pose proof (mix_reg_range _ _ t2 HL2) as HR2.
pose proof (mix_reg_range _ _ t3 HL3) as HR3.
pose proof (mix_reg_range _ _ t4 HL4) as HR4.
pose proof (mix_reg_range _ _ t5 HL5) as HR5.
pose proof (mix_reg_range _ _ t6 HL6) as HR6.
pose proof (mix_reg_range _ _ t11 HL11) as HR11.
pose proof (mix_reg_range _ _ t16 HL16) as HR16.
pose proof (mix_reg_range _ _ t21 HL21) as HR21.
pose proof (mix_reg_range _ _ t22 HL22) as HR22.
pose proof (mix_reg_range _ _ t23 HL23) as HR23.
pose proof (mix_reg_range _ _ t24 HL24) as HR24.
pose proof (mix_reg_range _ _ t25 HL25) as HR25.
pose proof (mix_reg_range _ _ t26 HL26) as HR26.
pose proof (mix_reg_range _ _ t31 HL31) as HR31.
pose proof (mix_reg_range _ _ t36 HL36) as HR36.
pose proof (mix_reg_range _ _ t41 HL41) as HR41.
pose proof (mix_reg_range _ _ t46 HL46) as HR46.
pose proof (mix_reg_range _ _ t51 HL51) as HR51.
pose proof (mix_reg_range _ _ t56 HL56) as HR56.
pose proof (mix_reg_range _ _ t61 HL61) as HR61.
pose proof (mix_reg_range _ _ t66 HL66) as HR66.
pose proof (mix_reg_range _ _ t71 HL71) as HR71.
pose proof (mix_reg_range _ _ t76 HL76) as HR76.
pose proof (mix_reg_range _ _ t81 HL81) as HR81.
pose proof (mix_reg_range _ _ t86 HL86) as HR86.
assert (HR87:reg_range t87) by (rewrite HL87;apply mov_reg_range).
assert (HR88:reg_range t88) by (rewrite HL88;apply mov_reg_range).
assert (HR89:reg_range t89) by (rewrite HL89;apply mov_reg_range).
assert (HR90:reg_range t90) by (rewrite HL90;apply mov_reg_range).
assert (HR91:reg_range t91) by (rewrite HL91;apply mov_reg_range).
pose proof (mix_reg_range _ _ t96 HL96) as HR96.
pose proof (mix_reg_range _ _ t101 HL101) as HR101.
pose proof (mix_reg_range _ _ t106 HL106) as HR106.
pose proof (mix_reg_range _ _ t109 HL109) as HR109.
pose proof (mix_reg_range _ _ t112 HL112) as HR112.
pose proof (mix_reg_range _ _ t115 HL115) as HR115.
pose proof (mix_reg_range _ _ t118 HL118) as HR118.
pose proof (mix_reg_range _ _ t121 HL121) as HR121.
pose proof (mix_reg_range _ _ t124 HL124) as HR124.
pose proof (mix_reg_range _ _ t127 HL127) as HR127.
pose proof (mix_reg_range _ _ t130 HL130) as HR130.
pose proof (reg_observes_self t0 HR0) as HO0.
pose proof (reg_observes_fma t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 1 t7 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF7) as HO7.
pose proof (reg_observes_fma t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t8 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF8) as HO8.
assert (HO9:reg_observes t9 (fun j=>(lane j t0))) by (rewrite HF9;exact HO0).
assert (HO10:reg_observes t10 (fun j=>(lane j t0))) by (rewrite HF10;exact HO0).
pose proof (reg_observes_fma t7 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 1 t12 _ HO7 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF12) as HO12.
pose proof (reg_observes_fma t8 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 1 t13 _ HO8 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF13) as HO13.
assert (HO14:reg_observes t14 (fun j=>(lane j t0))) by (rewrite HF14;exact HO9).
assert (HO15:reg_observes t15 (fun j=>(lane j t0))) by (rewrite HF15;exact HO10).
pose proof (reg_observes_fma t12 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t17 _ HO12 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF17) as HO17.
pose proof (reg_observes_fma t13 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 1 t18 _ HO13 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF18) as HO18.
assert (HO19:reg_observes t19 (fun j=>(lane j t0))) by (rewrite HF19;exact HO14).
assert (HO20:reg_observes t20 (fun j=>(lane j t0))) by (rewrite HF20;exact HO15).
pose proof (reg_observes_fma t17 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 2 t27 _ HO17 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF27) as HO27.
pose proof (reg_observes_fma t18 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t28 _ HO18 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF28) as HO28.
pose proof (reg_observes_fma t19 t21 t22 0 t29 _ HO19 HR21 HR22 ltac:(lia) HF29) as HO29.
pose proof (reg_observes_fma t20 t21 t24 0 t30 _ HO20 HR21 HR24 ltac:(lia) HF30) as HO30.
pose proof (reg_observes_fma t27 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 2 t32 _ HO27 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF32) as HO32.
pose proof (reg_observes_fma t28 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 2 t33 _ HO28 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF33) as HO33.
pose proof (reg_observes_fma t29 t31 t23 0 t34 _ HO29 HR31 HR23 ltac:(lia) HF34) as HO34.
pose proof (reg_observes_fma t30 t31 t25 0 t35 _ HO30 HR31 HR25 ltac:(lia) HF35) as HO35.
pose proof (reg_observes_fma t32 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t37 _ HO32 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF37) as HO37.
pose proof (reg_observes_fma t33 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 2 t38 _ HO33 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF38) as HO38.
pose proof (reg_observes_fma t34 t36 t24 0 t39 _ HO34 HR36 HR24 ltac:(lia) HF39) as HO39.
pose proof (reg_observes_fma t35 t36 t26 0 t40 _ HO35 HR36 HR26 ltac:(lia) HF40) as HO40.
pose proof (reg_observes_fma t37 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 3 t42 _ HO37 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF42) as HO42.
pose proof (reg_observes_fma t38 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t43 _ HO38 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF43) as HO43.
pose proof (reg_observes_fma t39 t41 t22 1 t44 _ HO39 HR41 HR22 ltac:(lia) HF44) as HO44.
pose proof (reg_observes_fma t40 t41 t24 1 t45 _ HO40 HR41 HR24 ltac:(lia) HF45) as HO45.
pose proof (reg_observes_fma t42 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 3 t47 _ HO42 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF47) as HO47.
pose proof (reg_observes_fma t43 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 3 t48 _ HO43 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF48) as HO48.
pose proof (reg_observes_fma t44 t46 t23 1 t49 _ HO44 HR46 HR23 ltac:(lia) HF49) as HO49.
pose proof (reg_observes_fma t45 t46 t25 1 t50 _ HO45 HR46 HR25 ltac:(lia) HF50) as HO50.
pose proof (reg_observes_fma t47 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t52 _ HO47 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF52) as HO52.
pose proof (reg_observes_fma t48 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 3 t53 _ HO48 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF53) as HO53.
pose proof (reg_observes_fma t49 t51 t24 1 t54 _ HO49 HR51 HR24 ltac:(lia) HF54) as HO54.
pose proof (reg_observes_fma t50 t51 t26 1 t55 _ HO50 HR51 HR26 ltac:(lia) HF55) as HO55.
pose proof (reg_observes_fma t52 t56 t2 0 t57 _ HO52 HR56 HR2 ltac:(lia) HF57) as HO57.
pose proof (reg_observes_fma t53 t56 t4 0 t58 _ HO53 HR56 HR4 ltac:(lia) HF58) as HO58.
assert (HO59:reg_observes t59 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF59;exact HO54).
assert (HO60:reg_observes t60 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF60;exact HO55).
pose proof (reg_observes_fma t57 t61 t3 0 t62 _ HO57 HR61 HR3 ltac:(lia) HF62) as HO62.
pose proof (reg_observes_fma t58 t61 t5 0 t63 _ HO58 HR61 HR5 ltac:(lia) HF63) as HO63.
assert (HO64:reg_observes t64 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF64;exact HO59).
assert (HO65:reg_observes t65 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF65;exact HO60).
pose proof (reg_observes_fma t62 t66 t4 0 t67 _ HO62 HR66 HR4 ltac:(lia) HF67) as HO67.
pose proof (reg_observes_fma t63 t66 t6 0 t68 _ HO63 HR66 HR6 ltac:(lia) HF68) as HO68.
assert (HO69:reg_observes t69 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF69;exact HO64).
assert (HO70:reg_observes t70 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF70;exact HO65).
pose proof (reg_observes_fma t67 t71 t2 1 t72 _ HO67 HR71 HR2 ltac:(lia) HF72) as HO72.
pose proof (reg_observes_fma t68 t71 t4 1 t73 _ HO68 HR71 HR4 ltac:(lia) HF73) as HO73.
assert (HO74:reg_observes t74 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF74;exact HO69).
assert (HO75:reg_observes t75 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF75;exact HO70).
pose proof (reg_observes_fma t72 t76 t3 1 t77 _ HO72 HR76 HR3 ltac:(lia) HF77) as HO77.
pose proof (reg_observes_fma t73 t76 t5 1 t78 _ HO73 HR76 HR5 ltac:(lia) HF78) as HO78.
assert (HO79:reg_observes t79 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF79;exact HO74).
assert (HO80:reg_observes t80 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF80;exact HO75).
pose proof (reg_observes_fma t77 t81 t4 1 t82 _ HO77 HR81 HR4 ltac:(lia) HF82) as HO82.
pose proof (reg_observes_fma t78 t81 t6 1 t83 _ HO78 HR81 HR6 ltac:(lia) HF83) as HO83.
assert (HO84:reg_observes t84 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)))) by (rewrite HF84;exact HO79).
assert (HO85:reg_observes t85 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)))) by (rewrite HF85;exact HO80).
pose proof (reg_observes_fma t82 t86 t2 2 t92 _ HO82 HR86 HR2 ltac:(lia) HF92) as HO92.
pose proof (reg_observes_fma t83 t86 t4 2 t93 _ HO83 HR86 HR4 ltac:(lia) HF93) as HO93.
pose proof (reg_observes_fma t84 t86 t87 0 t94 _ HO84 HR86 HR87 ltac:(lia) HF94) as HO94.
pose proof (reg_observes_fma t85 t86 t89 0 t95 _ HO85 HR86 HR89 ltac:(lia) HF95) as HO95.
pose proof (reg_observes_fma t92 t96 t3 2 t97 _ HO92 HR96 HR3 ltac:(lia) HF97) as HO97.
pose proof (reg_observes_fma t93 t96 t5 2 t98 _ HO93 HR96 HR5 ltac:(lia) HF98) as HO98.
pose proof (reg_observes_fma t94 t96 t88 0 t99 _ HO94 HR96 HR88 ltac:(lia) HF99) as HO99.
pose proof (reg_observes_fma t95 t96 t90 0 t100 _ HO95 HR96 HR90 ltac:(lia) HF100) as HO100.
pose proof (reg_observes_fma t97 t101 t4 2 t102 _ HO97 HR101 HR4 ltac:(lia) HF102) as HO102.
pose proof (reg_observes_fma t98 t101 t6 2 t103 _ HO98 HR101 HR6 ltac:(lia) HF103) as HO103.
pose proof (reg_observes_fma t99 t101 t89 0 t104 _ HO99 HR101 HR89 ltac:(lia) HF104) as HO104.
pose proof (reg_observes_fma t100 t101 t91 0 t105 _ HO100 HR101 HR91 ltac:(lia) HF105) as HO105.
pose proof (reg_observes_fma t102 t106 t2 3 t107 _ HO102 HR106 HR2 ltac:(lia) HF107) as HO107.
pose proof (reg_observes_fma t103 t106 t4 3 t108 _ HO103 HR106 HR4 ltac:(lia) HF108) as HO108.
pose proof (reg_observes_fma t107 t109 t3 3 t110 _ HO107 HR109 HR3 ltac:(lia) HF110) as HO110.
pose proof (reg_observes_fma t108 t109 t5 3 t111 _ HO108 HR109 HR5 ltac:(lia) HF111) as HO111.
pose proof (reg_observes_fma t110 t112 t4 3 t113 _ HO110 HR112 HR4 ltac:(lia) HF113) as HO113.
pose proof (reg_observes_fma t111 t112 t6 3 t114 _ HO111 HR112 HR6 ltac:(lia) HF114) as HO114.
pose proof (reg_observes_fma t113 t115 t22 0 t116 _ HO113 HR115 HR22 ltac:(lia) HF116) as HO116.
pose proof (reg_observes_fma t114 t115 t24 0 t117 _ HO114 HR115 HR24 ltac:(lia) HF117) as HO117.
pose proof (reg_observes_fma t116 t118 t23 0 t119 _ HO116 HR118 HR23 ltac:(lia) HF119) as HO119.
pose proof (reg_observes_fma t117 t118 t25 0 t120 _ HO117 HR118 HR25 ltac:(lia) HF120) as HO120.
pose proof (reg_observes_fma t119 t121 t24 0 t122 _ HO119 HR121 HR24 ltac:(lia) HF122) as HO122.
pose proof (reg_observes_fma t120 t121 t26 0 t123 _ HO120 HR121 HR26 ltac:(lia) HF123) as HO123.
pose proof (reg_observes_fma t122 t124 t22 1 t125 _ HO122 HR124 HR22 ltac:(lia) HF125) as HO125.
pose proof (reg_observes_fma t123 t124 t24 1 t126 _ HO123 HR124 HR24 ltac:(lia) HF126) as HO126.
pose proof (reg_observes_fma t125 t127 t23 1 t128 _ HO125 HR127 HR23 ltac:(lia) HF128) as HO128.
pose proof (reg_observes_fma t126 t127 t25 1 t129 _ HO126 HR127 HR25 ltac:(lia) HF129) as HO129.
pose proof (reg_observes_fma t128 t130 t24 1 t131 _ HO128 HR130 HR24 ltac:(lia) HF131) as HO131.
pose proof (reg_observes_fma t129 t130 t26 1 t132 _ HO129 HR130 HR26 ltac:(lia) HF132) as HO132.
exists t0, t106, t109, t112, t115, t118, t121, t124, t127, t130;exact (conj HL0 (conj HL106 (conj HL109 (conj HL112 (conj HL115 (conj HL118 (conj HL121 (conj HL124 (conj HL127 (conj HL130 (conj HO131 (conj HO132 (conj HO104 HO105))))))))))))).
Qed.
Print Assumptions tail_history_observe_2.
Lemma tail_history_observe_3 : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
N-K=3 -> merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
exists t0 t106 t109 t112 t115 t118 t121 t124 t127 t130:list Z, (n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+0) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t0) /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+76) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t106 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+80) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t109 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+84) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t112 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+88) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t115 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+92) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t118 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+96) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t121 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+100) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t124 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+104) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t127 /\
n_vld1q_f32_mix_rel ((Weights+448*B-Weights) ÷ 4+108) (some_all (snapshot F Weights (112*((Cn+3) ÷ 4)))) t130 /\
reg_observes t131 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t56) (lane 0 t2)) (lane j t61) (lane 0 t3)) (lane j t66) (lane 0 t4)) (lane j t71) (lane 1 t2)) (lane j t76) (lane 1 t3)) (lane j t81) (lane 1 t4)) (lane j t86) (lane 2 t2)) (lane j t96) (lane 2 t3)) (lane j t101) (lane 2 t4)) (lane j t106) (lane 3 t2)) (lane j t109) (lane 3 t3)) (lane j t112) (lane 3 t4)) (lane j t115) (lane 0 t22)) (lane j t118) (lane 0 t23)) (lane j t121) (lane 0 t24)) (lane j t124) (lane 1 t22)) (lane j t127) (lane 1 t23)) (lane j t130) (lane 1 t24))) /\
reg_observes t132 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t11) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t16) (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t21) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t31) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t36) (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t41) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K))) (lane j t46) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K))) (lane j t51) (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K))) (lane j t56) (lane 0 t4)) (lane j t61) (lane 0 t5)) (lane j t66) (lane 0 t6)) (lane j t71) (lane 1 t4)) (lane j t76) (lane 1 t5)) (lane j t81) (lane 1 t6)) (lane j t86) (lane 2 t4)) (lane j t96) (lane 2 t5)) (lane j t101) (lane 2 t6)) (lane j t106) (lane 3 t4)) (lane j t109) (lane 3 t5)) (lane j t112) (lane 3 t6)) (lane j t115) (lane 0 t24)) (lane j t118) (lane 0 t25)) (lane j t121) (lane 0 t26)) (lane j t124) (lane 1 t24)) (lane j t127) (lane 1 t25)) (lane j t130) (lane 1 t26))) /\
reg_observes t104 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 3 t2)) (lane j t11) (lane 3 t3)) (lane j t16) (lane 3 t4)) (lane j t21) (lane 0 t22)) (lane j t31) (lane 0 t23)) (lane j t36) (lane 0 t24)) (lane j t41) (lane 1 t22)) (lane j t46) (lane 1 t23)) (lane j t51) (lane 1 t24)) (lane j t56) (lane 2 t22)) (lane j t61) (lane 2 t23)) (lane j t66) (lane 2 t24)) (lane j t71) (lane 3 t22)) (lane j t76) (lane 3 t23)) (lane j t81) (lane 3 t24)) (lane j t86) (lane 0 t87)) (lane j t96) (lane 0 t88)) (lane j t101) (lane 0 t89))) /\
reg_observes t105 (fun j=>(nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (nl_fma (lane j t0) (lane j t1) (lane 3 t4)) (lane j t11) (lane 3 t5)) (lane j t16) (lane 3 t6)) (lane j t21) (lane 0 t24)) (lane j t31) (lane 0 t25)) (lane j t36) (lane 0 t26)) (lane j t41) (lane 1 t24)) (lane j t46) (lane 1 t25)) (lane j t51) (lane 1 t26)) (lane j t56) (lane 2 t24)) (lane j t61) (lane 2 t25)) (lane j t66) (lane 2 t26)) (lane j t71) (lane 3 t24)) (lane j t76) (lane 3 t25)) (lane j t81) (lane 3 t26)) (lane j t86) (lane 0 t89)) (lane j t96) (lane 0 t90)) (lane j t101) (lane 0 t91))).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 Hrem HH.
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
assert (HG:(2<?N-K)=true) by (apply Z.ltb_lt;lia).
assert (HE:(2<=?N-K)=true) by (apply Z.leb_le;lia).
rewrite ?HG,?HE in *.
pose proof (mix_reg_range _ _ t0 HL0) as HR0.
pose proof (mix_reg_range _ _ t1 HL1) as HR1.
pose proof (mix_reg_range _ _ t2 HL2) as HR2.
pose proof (mix_reg_range _ _ t3 HL3) as HR3.
pose proof (mix_reg_range _ _ t4 HL4) as HR4.
pose proof (mix_reg_range _ _ t5 HL5) as HR5.
pose proof (mix_reg_range _ _ t6 HL6) as HR6.
pose proof (mix_reg_range _ _ t11 HL11) as HR11.
pose proof (mix_reg_range _ _ t16 HL16) as HR16.
pose proof (mix_reg_range _ _ t21 HL21) as HR21.
pose proof (mix_reg_range _ _ t22 HL22) as HR22.
pose proof (mix_reg_range _ _ t23 HL23) as HR23.
pose proof (mix_reg_range _ _ t24 HL24) as HR24.
pose proof (mix_reg_range _ _ t25 HL25) as HR25.
pose proof (mix_reg_range _ _ t26 HL26) as HR26.
pose proof (mix_reg_range _ _ t31 HL31) as HR31.
pose proof (mix_reg_range _ _ t36 HL36) as HR36.
pose proof (mix_reg_range _ _ t41 HL41) as HR41.
pose proof (mix_reg_range _ _ t46 HL46) as HR46.
pose proof (mix_reg_range _ _ t51 HL51) as HR51.
pose proof (mix_reg_range _ _ t56 HL56) as HR56.
pose proof (mix_reg_range _ _ t61 HL61) as HR61.
pose proof (mix_reg_range _ _ t66 HL66) as HR66.
pose proof (mix_reg_range _ _ t71 HL71) as HR71.
pose proof (mix_reg_range _ _ t76 HL76) as HR76.
pose proof (mix_reg_range _ _ t81 HL81) as HR81.
pose proof (mix_reg_range _ _ t86 HL86) as HR86.
assert (HR87:reg_range t87) by (rewrite HL87;apply lane_load_range;apply mov_reg_range).
assert (HR88:reg_range t88) by (rewrite HL88;apply lane_load_range;apply mov_reg_range).
assert (HR89:reg_range t89) by (rewrite HL89;apply lane_load_range;apply mov_reg_range).
assert (HR90:reg_range t90) by (rewrite HL90;apply lane_load_range;apply mov_reg_range).
assert (HR91:reg_range t91) by (rewrite HL91;apply lane_load_range;apply mov_reg_range).
pose proof (mix_reg_range _ _ t96 HL96) as HR96.
pose proof (mix_reg_range _ _ t101 HL101) as HR101.
pose proof (mix_reg_range _ _ t106 HL106) as HR106.
pose proof (mix_reg_range _ _ t109 HL109) as HR109.
pose proof (mix_reg_range _ _ t112 HL112) as HR112.
pose proof (mix_reg_range _ _ t115 HL115) as HR115.
pose proof (mix_reg_range _ _ t118 HL118) as HR118.
pose proof (mix_reg_range _ _ t121 HL121) as HR121.
pose proof (mix_reg_range _ _ t124 HL124) as HR124.
pose proof (mix_reg_range _ _ t127 HL127) as HR127.
pose proof (mix_reg_range _ _ t130 HL130) as HR130.
pose proof (reg_observes_self t0 HR0) as HO0.
pose proof (reg_observes_fma t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 1 t7 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF7) as HO7.
pose proof (reg_observes_fma t0 t1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t8 _ HO0 HR1 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF8) as HO8.
pose proof (reg_observes_fma t0 t1 t2 3 t9 _ HO0 HR1 HR2 ltac:(lia) HF9) as HO9.
pose proof (reg_observes_fma t0 t1 t4 3 t10 _ HO0 HR1 HR4 ltac:(lia) HF10) as HO10.
pose proof (reg_observes_fma t7 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 1 t12 _ HO7 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF12) as HO12.
pose proof (reg_observes_fma t8 t11 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 1 t13 _ HO8 HR11 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF13) as HO13.
pose proof (reg_observes_fma t9 t11 t3 3 t14 _ HO9 HR11 HR3 ltac:(lia) HF14) as HO14.
pose proof (reg_observes_fma t10 t11 t5 3 t15 _ HO10 HR11 HR5 ltac:(lia) HF15) as HO15.
pose proof (reg_observes_fma t12 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 1 t17 _ HO12 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF17) as HO17.
pose proof (reg_observes_fma t13 t16 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 1 t18 _ HO13 HR16 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF18) as HO18.
pose proof (reg_observes_fma t14 t16 t4 3 t19 _ HO14 HR16 HR4 ltac:(lia) HF19) as HO19.
pose proof (reg_observes_fma t15 t16 t6 3 t20 _ HO15 HR16 HR6 ltac:(lia) HF20) as HO20.
pose proof (reg_observes_fma t17 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 2 t27 _ HO17 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF27) as HO27.
pose proof (reg_observes_fma t18 t21 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t28 _ HO18 HR21 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF28) as HO28.
pose proof (reg_observes_fma t19 t21 t22 0 t29 _ HO19 HR21 HR22 ltac:(lia) HF29) as HO29.
pose proof (reg_observes_fma t20 t21 t24 0 t30 _ HO20 HR21 HR24 ltac:(lia) HF30) as HO30.
pose proof (reg_observes_fma t27 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 2 t32 _ HO27 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF32) as HO32.
pose proof (reg_observes_fma t28 t31 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 2 t33 _ HO28 HR31 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF33) as HO33.
pose proof (reg_observes_fma t29 t31 t23 0 t34 _ HO29 HR31 HR23 ltac:(lia) HF34) as HO34.
pose proof (reg_observes_fma t30 t31 t25 0 t35 _ HO30 HR31 HR25 ltac:(lia) HF35) as HO35.
pose proof (reg_observes_fma t32 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 2 t37 _ HO32 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF37) as HO37.
pose proof (reg_observes_fma t33 t36 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 2 t38 _ HO33 HR36 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF38) as HO38.
pose proof (reg_observes_fma t34 t36 t24 0 t39 _ HO34 HR36 HR24 ltac:(lia) HF39) as HO39.
pose proof (reg_observes_fma t35 t36 t26 0 t40 _ HO35 HR36 HR26 ltac:(lia) HF40) as HO40.
pose proof (reg_observes_fma t37 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) 3 t42 _ HO37 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K) ltac:(lia) HF42) as HO42.
pose proof (reg_observes_fma t38 t41 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t43 _ HO38 HR41 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF43) as HO43.
pose proof (reg_observes_fma t39 t41 t22 1 t44 _ HO39 HR41 HR22 ltac:(lia) HF44) as HO44.
pose proof (reg_observes_fma t40 t41 t24 1 t45 _ HO40 HR41 HR24 ltac:(lia) HF45) as HO45.
pose proof (reg_observes_fma t42 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) 3 t47 _ HO42 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K) ltac:(lia) HF47) as HO47.
pose proof (reg_observes_fma t43 t46 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) 3 t48 _ HO43 HR46 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K) ltac:(lia) HF48) as HO48.
pose proof (reg_observes_fma t44 t46 t23 1 t49 _ HO44 HR46 HR23 ltac:(lia) HF49) as HO49.
pose proof (reg_observes_fma t45 t46 t25 1 t50 _ HO45 HR46 HR25 ltac:(lia) HF50) as HO50.
pose proof (reg_observes_fma t47 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) 3 t52 _ HO47 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K) ltac:(lia) HF52) as HO52.
pose proof (reg_observes_fma t48 t51 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) 3 t53 _ HO48 HR51 (carry_reg_range F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K) ltac:(lia) HF53) as HO53.
pose proof (reg_observes_fma t49 t51 t24 1 t54 _ HO49 HR51 HR24 ltac:(lia) HF54) as HO54.
pose proof (reg_observes_fma t50 t51 t26 1 t55 _ HO50 HR51 HR26 ltac:(lia) HF55) as HO55.
pose proof (reg_observes_fma t52 t56 t2 0 t57 _ HO52 HR56 HR2 ltac:(lia) HF57) as HO57.
pose proof (reg_observes_fma t53 t56 t4 0 t58 _ HO53 HR56 HR4 ltac:(lia) HF58) as HO58.
pose proof (reg_observes_fma t54 t56 t22 2 t59 _ HO54 HR56 HR22 ltac:(lia) HF59) as HO59.
pose proof (reg_observes_fma t55 t56 t24 2 t60 _ HO55 HR56 HR24 ltac:(lia) HF60) as HO60.
pose proof (reg_observes_fma t57 t61 t3 0 t62 _ HO57 HR61 HR3 ltac:(lia) HF62) as HO62.
pose proof (reg_observes_fma t58 t61 t5 0 t63 _ HO58 HR61 HR5 ltac:(lia) HF63) as HO63.
pose proof (reg_observes_fma t59 t61 t23 2 t64 _ HO59 HR61 HR23 ltac:(lia) HF64) as HO64.
pose proof (reg_observes_fma t60 t61 t25 2 t65 _ HO60 HR61 HR25 ltac:(lia) HF65) as HO65.
pose proof (reg_observes_fma t62 t66 t4 0 t67 _ HO62 HR66 HR4 ltac:(lia) HF67) as HO67.
pose proof (reg_observes_fma t63 t66 t6 0 t68 _ HO63 HR66 HR6 ltac:(lia) HF68) as HO68.
pose proof (reg_observes_fma t64 t66 t24 2 t69 _ HO64 HR66 HR24 ltac:(lia) HF69) as HO69.
pose proof (reg_observes_fma t65 t66 t26 2 t70 _ HO65 HR66 HR26 ltac:(lia) HF70) as HO70.
pose proof (reg_observes_fma t67 t71 t2 1 t72 _ HO67 HR71 HR2 ltac:(lia) HF72) as HO72.
pose proof (reg_observes_fma t68 t71 t4 1 t73 _ HO68 HR71 HR4 ltac:(lia) HF73) as HO73.
pose proof (reg_observes_fma t69 t71 t22 3 t74 _ HO69 HR71 HR22 ltac:(lia) HF74) as HO74.
pose proof (reg_observes_fma t70 t71 t24 3 t75 _ HO70 HR71 HR24 ltac:(lia) HF75) as HO75.
pose proof (reg_observes_fma t72 t76 t3 1 t77 _ HO72 HR76 HR3 ltac:(lia) HF77) as HO77.
pose proof (reg_observes_fma t73 t76 t5 1 t78 _ HO73 HR76 HR5 ltac:(lia) HF78) as HO78.
pose proof (reg_observes_fma t74 t76 t23 3 t79 _ HO74 HR76 HR23 ltac:(lia) HF79) as HO79.
pose proof (reg_observes_fma t75 t76 t25 3 t80 _ HO75 HR76 HR25 ltac:(lia) HF80) as HO80.
pose proof (reg_observes_fma t77 t81 t4 1 t82 _ HO77 HR81 HR4 ltac:(lia) HF82) as HO82.
pose proof (reg_observes_fma t78 t81 t6 1 t83 _ HO78 HR81 HR6 ltac:(lia) HF83) as HO83.
pose proof (reg_observes_fma t79 t81 t24 3 t84 _ HO79 HR81 HR24 ltac:(lia) HF84) as HO84.
pose proof (reg_observes_fma t80 t81 t26 3 t85 _ HO80 HR81 HR26 ltac:(lia) HF85) as HO85.
pose proof (reg_observes_fma t82 t86 t2 2 t92 _ HO82 HR86 HR2 ltac:(lia) HF92) as HO92.
pose proof (reg_observes_fma t83 t86 t4 2 t93 _ HO83 HR86 HR4 ltac:(lia) HF93) as HO93.
pose proof (reg_observes_fma t84 t86 t87 0 t94 _ HO84 HR86 HR87 ltac:(lia) HF94) as HO94.
pose proof (reg_observes_fma t85 t86 t89 0 t95 _ HO85 HR86 HR89 ltac:(lia) HF95) as HO95.
pose proof (reg_observes_fma t92 t96 t3 2 t97 _ HO92 HR96 HR3 ltac:(lia) HF97) as HO97.
pose proof (reg_observes_fma t93 t96 t5 2 t98 _ HO93 HR96 HR5 ltac:(lia) HF98) as HO98.
pose proof (reg_observes_fma t94 t96 t88 0 t99 _ HO94 HR96 HR88 ltac:(lia) HF99) as HO99.
pose proof (reg_observes_fma t95 t96 t90 0 t100 _ HO95 HR96 HR90 ltac:(lia) HF100) as HO100.
pose proof (reg_observes_fma t97 t101 t4 2 t102 _ HO97 HR101 HR4 ltac:(lia) HF102) as HO102.
pose proof (reg_observes_fma t98 t101 t6 2 t103 _ HO98 HR101 HR6 ltac:(lia) HF103) as HO103.
pose proof (reg_observes_fma t99 t101 t89 0 t104 _ HO99 HR101 HR89 ltac:(lia) HF104) as HO104.
pose proof (reg_observes_fma t100 t101 t91 0 t105 _ HO100 HR101 HR91 ltac:(lia) HF105) as HO105.
pose proof (reg_observes_fma t102 t106 t2 3 t107 _ HO102 HR106 HR2 ltac:(lia) HF107) as HO107.
pose proof (reg_observes_fma t103 t106 t4 3 t108 _ HO103 HR106 HR4 ltac:(lia) HF108) as HO108.
pose proof (reg_observes_fma t107 t109 t3 3 t110 _ HO107 HR109 HR3 ltac:(lia) HF110) as HO110.
pose proof (reg_observes_fma t108 t109 t5 3 t111 _ HO108 HR109 HR5 ltac:(lia) HF111) as HO111.
pose proof (reg_observes_fma t110 t112 t4 3 t113 _ HO110 HR112 HR4 ltac:(lia) HF113) as HO113.
pose proof (reg_observes_fma t111 t112 t6 3 t114 _ HO111 HR112 HR6 ltac:(lia) HF114) as HO114.
pose proof (reg_observes_fma t113 t115 t22 0 t116 _ HO113 HR115 HR22 ltac:(lia) HF116) as HO116.
pose proof (reg_observes_fma t114 t115 t24 0 t117 _ HO114 HR115 HR24 ltac:(lia) HF117) as HO117.
pose proof (reg_observes_fma t116 t118 t23 0 t119 _ HO116 HR118 HR23 ltac:(lia) HF119) as HO119.
pose proof (reg_observes_fma t117 t118 t25 0 t120 _ HO117 HR118 HR25 ltac:(lia) HF120) as HO120.
pose proof (reg_observes_fma t119 t121 t24 0 t122 _ HO119 HR121 HR24 ltac:(lia) HF122) as HO122.
pose proof (reg_observes_fma t120 t121 t26 0 t123 _ HO120 HR121 HR26 ltac:(lia) HF123) as HO123.
pose proof (reg_observes_fma t122 t124 t22 1 t125 _ HO122 HR124 HR22 ltac:(lia) HF125) as HO125.
pose proof (reg_observes_fma t123 t124 t24 1 t126 _ HO123 HR124 HR24 ltac:(lia) HF126) as HO126.
pose proof (reg_observes_fma t125 t127 t23 1 t128 _ HO125 HR127 HR23 ltac:(lia) HF128) as HO128.
pose proof (reg_observes_fma t126 t127 t25 1 t129 _ HO126 HR127 HR25 ltac:(lia) HF129) as HO129.
pose proof (reg_observes_fma t128 t130 t24 1 t131 _ HO128 HR130 HR24 ltac:(lia) HF131) as HO131.
pose proof (reg_observes_fma t129 t130 t26 1 t132 _ HO129 HR130 HR26 ltac:(lia) HF132) as HO132.
exists t0, t106, t109, t112, t115, t118, t121, t124, t127, t130;exact (conj HL0 (conj HL106 (conj HL109 (conj HL112 (conj HL115 (conj HL118 (conj HL121 (conj HL124 (conj HL127 (conj HL130 (conj HO131 (conj HO132 (conj HO104 HO105))))))))))))).
Qed.
Print Assumptions tail_history_observe_3.
