(* Exact histories of the pinned unified RVV functions; no new intrinsic contracts. *)
From Coq Require Import ZArith List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model Memory.
Local Open Scope Z_scope.
Definition b_merge_4 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r80 r82 r84 r86 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists t1 r2 t3 r4 t5 r6 t7 r8 t9 t11 t13 t15 t17 t19 t21 t23 t25 t27 t29 t31 t33 t35 t37 t39 r40 t41 r42 r43 r44 r45 r46 r47 t49 t51 t53 t55 t57 t59 t61 t63 t65 t67 t69 t71 t73 t81 t83 t85 t87,
(Zlength t1=1*(Vmax-VL)) /\
(r0=(rv_vfmv_v_f_list VL 0++t1)) /\
(Zlength t3=1*(Vmax-VL)) /\
(r2=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*0)))++t3)) /\
(Zlength t5=1*(Vmax-VL)) /\
(r4=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*1)))++t5)) /\
(Zlength t7=1*(Vmax-VL)) /\
(r6=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*2)))++t7)) /\
(Zlength t9=1*(Vmax-VL)) /\
(r8=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*3)))++t9)) /\
(Zlength t11=1*(Vmax-VL)) /\
(r10=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*0)))++t11)) /\
(Zlength t13=1*(Vmax-VL)) /\
(r12=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*1)))++t13)) /\
(Zlength t15=1*(Vmax-VL)) /\
(r14=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*2)))++t15)) /\
(Zlength t17=1*(Vmax-VL)) /\
(r16=(rv_vfmv_v_f_list VL (bits32(get F (Weights+448*B+4*3)))++t17)) /\
(Zlength t19=1*(Vmax-VL)) /\
(r18=(rv_vmsge_vx_list VL IX 0++t19)) /\
(Zlength t21=1*(Vmax-VL)) /\
(r20=(rv_vmslt_vx_list VL IX (Model.s32 N)++t21)) /\
(Zlength t23=1*(Vmax-VL)) /\
(r22=(rv_vmand_list VL r18 r20++t23)) /\
(Zlength t25=1*(Vmax-VL)) /\
(r24=(rv_vadd_vx_i32_list VL IX 1++t25)) /\
(Zlength t27=1*(Vmax-VL)) /\
(r26=(rv_vmsge_vx_list VL r24 0++t27)) /\
(Zlength t29=1*(Vmax-VL)) /\
(r28=(rv_vmslt_vx_list VL r24 (Model.s32 N)++t29)) /\
(Zlength t31=1*(Vmax-VL)) /\
(r30=(rv_vmand_list VL r26 r28++t31)) /\
(Zlength t33=1*(Vmax-VL)) /\
(r32=(rv_vadd_vx_i32_list VL IX 2++t33)) /\
(Zlength t35=1*(Vmax-VL)) /\
(r34=(rv_vmsge_vx_list VL r32 0++t35)) /\
(Zlength t37=1*(Vmax-VL)) /\
(r36=(rv_vmslt_vx_list VL r32 (Model.s32 N)++t37)) /\
(Zlength t39=1*(Vmax-VL)) /\
(r38=(rv_vmand_list VL r34 r36++t39)) /\
(Zlength t41=6*(Vmax-VL)) /\
(r40=(rv_vlseg6_list Vmax VL (sublist (6*X) (3*N+6) (snapshot F (row_base Input Zero H N (2*Y-Top+0)-12) (3*N+6))) t41)) /\
(r42=rv_vget_list Vmax 0 r40) /\
(r43=rv_vget_list Vmax 1 r40) /\
(r44=rv_vget_list Vmax 2 r40) /\
(r45=rv_vget_list Vmax 3 r40) /\
(r46=rv_vget_list Vmax 4 r40) /\
(r47=rv_vget_list Vmax 5 r40) /\
(Zlength t49=1*(Vmax-VL)) /\
(r48=(rv_vmerge_vvm_list VL r0 r42 r22++t49)) /\
(Zlength t51=1*(Vmax-VL)) /\
(r50=(rv_vmerge_vvm_list VL r0 r43 r22++t51)) /\
(Zlength t53=1*(Vmax-VL)) /\
(r52=(rv_vmerge_vvm_list VL r0 r44 r22++t53)) /\
(Zlength t55=1*(Vmax-VL)) /\
(r54=(rv_vmerge_vvm_list VL r0 r45 r30++t55)) /\
(Zlength t57=1*(Vmax-VL)) /\
(r56=(rv_vmerge_vvm_list VL r0 r46 r30++t57)) /\
(Zlength t59=1*(Vmax-VL)) /\
(r58=(rv_vmerge_vvm_list VL r0 r47 r30++t59)) /\
(Zlength t61=1*(Vmax-VL)) /\
(r60=(rv_vfslide1down_vf_list VL r42 (bits32(get F (row_base Input Zero H N (2*Y-Top+0)-12+24*X+4*(6*VL+0))))++t61)) /\
(Zlength t63=1*(Vmax-VL)) /\
(r62=(rv_vmerge_vvm_list VL r0 r60 r38++t63)) /\
(Zlength t65=1*(Vmax-VL)) /\
(r64=(rv_vfslide1down_vf_list VL r43 (bits32(get F (row_base Input Zero H N (2*Y-Top+0)-12+24*X+4*(6*VL+1))))++t65)) /\
(Zlength t67=1*(Vmax-VL)) /\
(r66=(rv_vmerge_vvm_list VL r0 r64 r38++t67)) /\
(Zlength t69=1*(Vmax-VL)) /\
(r68=(rv_vfslide1down_vf_list VL r44 (bits32(get F (row_base Input Zero H N (2*Y-Top+0)-12+24*X+4*(6*VL+2))))++t69)) /\
(Zlength t71=1*(Vmax-VL)) /\
(r70=(rv_vmerge_vvm_list VL r0 r68 r38++t71)) /\
(Zlength t73=6*(Vmax-VL)) /\
(r72=(rv_vlseg6_list Vmax VL (sublist (6*X) (3*N+6) (snapshot F (row_base Input Zero H N (2*Y-Top+1)-12) (3*N+6))) t73)) /\
(r74=rv_vget_list Vmax 0 r72) /\
(r75=rv_vget_list Vmax 1 r72) /\
(r76=rv_vget_list Vmax 2 r72) /\
(r77=rv_vget_list Vmax 3 r72) /\
(r78=rv_vget_list Vmax 4 r72) /\
(r79=rv_vget_list Vmax 5 r72) /\
(Zlength t81=1*(Vmax-VL)) /\
(r80=(rv_vfmacc_vf_list VL r2 r48 (bits32(get F (Weights+448*B+4*4)))++t81)) /\
(Zlength t83=1*(Vmax-VL)) /\
(r82=(rv_vfmacc_vf_list VL r4 r48 (bits32(get F (Weights+448*B+4*5)))++t83)) /\
(Zlength t85=1*(Vmax-VL)) /\
(r84=(rv_vfmacc_vf_list VL r6 r48 (bits32(get F (Weights+448*B+4*6)))++t85)) /\
(Zlength t87=1*(Vmax-VL)) /\
(r86=(rv_vfmacc_vf_list VL r8 r48 (bits32(get F (Weights+448*B+4*7)))++t87)).

Definition b_merge_8 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r88 r90 r92 r94 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r80 r82 r84 r86 t89 t91 t93 t95,
(b_merge_4 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r80 r82 r84 r86 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t89=1*(Vmax-VL)) /\
(r88=(rv_vfmacc_vf_list VL r80 r50 (bits32(get F (Weights+448*B+4*16)))++t89)) /\
(Zlength t91=1*(Vmax-VL)) /\
(r90=(rv_vfmacc_vf_list VL r82 r50 (bits32(get F (Weights+448*B+4*17)))++t91)) /\
(Zlength t93=1*(Vmax-VL)) /\
(r92=(rv_vfmacc_vf_list VL r84 r50 (bits32(get F (Weights+448*B+4*18)))++t93)) /\
(Zlength t95=1*(Vmax-VL)) /\
(r94=(rv_vfmacc_vf_list VL r86 r50 (bits32(get F (Weights+448*B+4*19)))++t95)).

Definition b_merge_12 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r96 r98 r100 r102 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r88 r90 r92 r94 t97 t99 t101 t103,
(b_merge_8 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r88 r90 r92 r94 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t97=1*(Vmax-VL)) /\
(r96=(rv_vfmacc_vf_list VL r88 r52 (bits32(get F (Weights+448*B+4*28)))++t97)) /\
(Zlength t99=1*(Vmax-VL)) /\
(r98=(rv_vfmacc_vf_list VL r90 r52 (bits32(get F (Weights+448*B+4*29)))++t99)) /\
(Zlength t101=1*(Vmax-VL)) /\
(r100=(rv_vfmacc_vf_list VL r92 r52 (bits32(get F (Weights+448*B+4*30)))++t101)) /\
(Zlength t103=1*(Vmax-VL)) /\
(r102=(rv_vfmacc_vf_list VL r94 r52 (bits32(get F (Weights+448*B+4*31)))++t103)).

Definition b_merge_16 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r110 r112 r114 r116 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r96 r98 r100 r102 t105 t107 t109 t111 t113 t115 t117,
(b_merge_12 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r96 r98 r100 r102 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t105=1*(Vmax-VL)) /\
(r104=(rv_vmerge_vvm_list VL r0 r74 r22++t105)) /\
(Zlength t107=1*(Vmax-VL)) /\
(r106=(rv_vmerge_vvm_list VL r0 r75 r22++t107)) /\
(Zlength t109=1*(Vmax-VL)) /\
(r108=(rv_vmerge_vvm_list VL r0 r76 r22++t109)) /\
(Zlength t111=1*(Vmax-VL)) /\
(r110=(rv_vfmacc_vf_list VL r96 r54 (bits32(get F (Weights+448*B+4*40)))++t111)) /\
(Zlength t113=1*(Vmax-VL)) /\
(r112=(rv_vfmacc_vf_list VL r98 r54 (bits32(get F (Weights+448*B+4*41)))++t113)) /\
(Zlength t115=1*(Vmax-VL)) /\
(r114=(rv_vfmacc_vf_list VL r100 r54 (bits32(get F (Weights+448*B+4*42)))++t115)) /\
(Zlength t117=1*(Vmax-VL)) /\
(r116=(rv_vfmacc_vf_list VL r102 r54 (bits32(get F (Weights+448*B+4*43)))++t117)).

Definition b_merge_20 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r118 r120 r122 r124 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r110 r112 r114 r116 t119 t121 t123 t125,
(b_merge_16 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r110 r112 r114 r116 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t119=1*(Vmax-VL)) /\
(r118=(rv_vfmacc_vf_list VL r110 r56 (bits32(get F (Weights+448*B+4*52)))++t119)) /\
(Zlength t121=1*(Vmax-VL)) /\
(r120=(rv_vfmacc_vf_list VL r112 r56 (bits32(get F (Weights+448*B+4*53)))++t121)) /\
(Zlength t123=1*(Vmax-VL)) /\
(r122=(rv_vfmacc_vf_list VL r114 r56 (bits32(get F (Weights+448*B+4*54)))++t123)) /\
(Zlength t125=1*(Vmax-VL)) /\
(r124=(rv_vfmacc_vf_list VL r116 r56 (bits32(get F (Weights+448*B+4*55)))++t125)).

Definition b_merge_24 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r126 r128 r130 r132 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r118 r120 r122 r124 t127 t129 t131 t133,
(b_merge_20 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r118 r120 r122 r124 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t127=1*(Vmax-VL)) /\
(r126=(rv_vfmacc_vf_list VL r118 r58 (bits32(get F (Weights+448*B+4*64)))++t127)) /\
(Zlength t129=1*(Vmax-VL)) /\
(r128=(rv_vfmacc_vf_list VL r120 r58 (bits32(get F (Weights+448*B+4*65)))++t129)) /\
(Zlength t131=1*(Vmax-VL)) /\
(r130=(rv_vfmacc_vf_list VL r122 r58 (bits32(get F (Weights+448*B+4*66)))++t131)) /\
(Zlength t133=1*(Vmax-VL)) /\
(r132=(rv_vfmacc_vf_list VL r124 r58 (bits32(get F (Weights+448*B+4*67)))++t133)).

Definition b_merge_28 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r140 r142 r144 r146 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r126 r128 r130 r132 t135 t137 t139 t141 t143 t145 t147,
(b_merge_24 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r126 r128 r130 r132 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t135=1*(Vmax-VL)) /\
(r134=(rv_vmerge_vvm_list VL r0 r77 r30++t135)) /\
(Zlength t137=1*(Vmax-VL)) /\
(r136=(rv_vmerge_vvm_list VL r0 r78 r30++t137)) /\
(Zlength t139=1*(Vmax-VL)) /\
(r138=(rv_vmerge_vvm_list VL r0 r79 r30++t139)) /\
(Zlength t141=1*(Vmax-VL)) /\
(r140=(rv_vfmacc_vf_list VL r126 r62 (bits32(get F (Weights+448*B+4*76)))++t141)) /\
(Zlength t143=1*(Vmax-VL)) /\
(r142=(rv_vfmacc_vf_list VL r128 r62 (bits32(get F (Weights+448*B+4*77)))++t143)) /\
(Zlength t145=1*(Vmax-VL)) /\
(r144=(rv_vfmacc_vf_list VL r130 r62 (bits32(get F (Weights+448*B+4*78)))++t145)) /\
(Zlength t147=1*(Vmax-VL)) /\
(r146=(rv_vfmacc_vf_list VL r132 r62 (bits32(get F (Weights+448*B+4*79)))++t147)).

Definition b_merge_32 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r148 r150 r152 r154 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68:list Z) : Prop :=
exists r140 r142 r144 r146 t149 t151 t153 t155,
(b_merge_28 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r140 r142 r144 r146 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t149=1*(Vmax-VL)) /\
(r148=(rv_vfmacc_vf_list VL r140 r66 (bits32(get F (Weights+448*B+4*88)))++t149)) /\
(Zlength t151=1*(Vmax-VL)) /\
(r150=(rv_vfmacc_vf_list VL r142 r66 (bits32(get F (Weights+448*B+4*89)))++t151)) /\
(Zlength t153=1*(Vmax-VL)) /\
(r152=(rv_vfmacc_vf_list VL r144 r66 (bits32(get F (Weights+448*B+4*90)))++t153)) /\
(Zlength t155=1*(Vmax-VL)) /\
(r154=(rv_vfmacc_vf_list VL r146 r66 (bits32(get F (Weights+448*B+4*91)))++t155)).

Definition b_merge_36 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r168 r170 r172 r174 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r148 r150 r152 r154 t157 t159 t161 t163 t165 t167 t169 t171 t173 t175,
(b_merge_32 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r148 r150 r152 r154 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68) /\
(Zlength t157=1*(Vmax-VL)) /\
(r156=(rv_vfslide1down_vf_list VL r74 (bits32(get F (row_base Input Zero H N (2*Y-Top+1)-12+24*X+4*(6*VL+0))))++t157)) /\
(Zlength t159=1*(Vmax-VL)) /\
(r158=(rv_vmerge_vvm_list VL r0 r156 r38++t159)) /\
(Zlength t161=1*(Vmax-VL)) /\
(r160=(rv_vfslide1down_vf_list VL r75 (bits32(get F (row_base Input Zero H N (2*Y-Top+1)-12+24*X+4*(6*VL+1))))++t161)) /\
(Zlength t163=1*(Vmax-VL)) /\
(r162=(rv_vmerge_vvm_list VL r0 r160 r38++t163)) /\
(Zlength t165=1*(Vmax-VL)) /\
(r164=(rv_vfslide1down_vf_list VL r76 (bits32(get F (row_base Input Zero H N (2*Y-Top+1)-12+24*X+4*(6*VL+2))))++t165)) /\
(Zlength t167=1*(Vmax-VL)) /\
(r166=(rv_vmerge_vvm_list VL r0 r164 r38++t167)) /\
(Zlength t169=1*(Vmax-VL)) /\
(r168=(rv_vfmacc_vf_list VL r148 r70 (bits32(get F (Weights+448*B+4*100)))++t169)) /\
(Zlength t171=1*(Vmax-VL)) /\
(r170=(rv_vfmacc_vf_list VL r150 r70 (bits32(get F (Weights+448*B+4*101)))++t171)) /\
(Zlength t173=1*(Vmax-VL)) /\
(r172=(rv_vfmacc_vf_list VL r152 r70 (bits32(get F (Weights+448*B+4*102)))++t173)) /\
(Zlength t175=1*(Vmax-VL)) /\
(r174=(rv_vfmacc_vf_list VL r154 r70 (bits32(get F (Weights+448*B+4*103)))++t175)).

Definition b_merge_40 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r184 r186 r188 r190 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r72 r74 r75 r76 r77 r78 r79 r168 r170 r172 r174 t177 t185 t187 t189 t191,
(b_merge_36 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r168 r170 r172 r174 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r72 r74 r75 r76 r77 r78 r79 r60 r64 r68 r156 r160 r164) /\
(Zlength t177=6*(Vmax-VL)) /\
(r176=(rv_vlseg6_list Vmax VL (sublist (6*X) (3*N+6) (snapshot F (row_base Input Zero H N (2*Y-Top+2)-12) (3*N+6))) t177)) /\
(r178=rv_vget_list Vmax 0 r176) /\
(r179=rv_vget_list Vmax 1 r176) /\
(r180=rv_vget_list Vmax 2 r176) /\
(r181=rv_vget_list Vmax 3 r176) /\
(r182=rv_vget_list Vmax 4 r176) /\
(r183=rv_vget_list Vmax 5 r176) /\
(Zlength t185=1*(Vmax-VL)) /\
(r184=(rv_vfmacc_vf_list VL r168 r104 (bits32(get F (Weights+448*B+4*8)))++t185)) /\
(Zlength t187=1*(Vmax-VL)) /\
(r186=(rv_vfmacc_vf_list VL r170 r104 (bits32(get F (Weights+448*B+4*9)))++t187)) /\
(Zlength t189=1*(Vmax-VL)) /\
(r188=(rv_vfmacc_vf_list VL r172 r104 (bits32(get F (Weights+448*B+4*10)))++t189)) /\
(Zlength t191=1*(Vmax-VL)) /\
(r190=(rv_vfmacc_vf_list VL r174 r104 (bits32(get F (Weights+448*B+4*11)))++t191)).

Definition b_merge_44 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r192 r194 r196 r198 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r184 r186 r188 r190 t193 t195 t197 t199,
(b_merge_40 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r184 r186 r188 r190 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t193=1*(Vmax-VL)) /\
(r192=(rv_vfmacc_vf_list VL r184 r106 (bits32(get F (Weights+448*B+4*20)))++t193)) /\
(Zlength t195=1*(Vmax-VL)) /\
(r194=(rv_vfmacc_vf_list VL r186 r106 (bits32(get F (Weights+448*B+4*21)))++t195)) /\
(Zlength t197=1*(Vmax-VL)) /\
(r196=(rv_vfmacc_vf_list VL r188 r106 (bits32(get F (Weights+448*B+4*22)))++t197)) /\
(Zlength t199=1*(Vmax-VL)) /\
(r198=(rv_vfmacc_vf_list VL r190 r106 (bits32(get F (Weights+448*B+4*23)))++t199)).

Definition b_merge_48 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r200 r202 r204 r206 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r192 r194 r196 r198 t201 t203 t205 t207,
(b_merge_44 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r192 r194 r196 r198 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t201=1*(Vmax-VL)) /\
(r200=(rv_vfmacc_vf_list VL r192 r108 (bits32(get F (Weights+448*B+4*32)))++t201)) /\
(Zlength t203=1*(Vmax-VL)) /\
(r202=(rv_vfmacc_vf_list VL r194 r108 (bits32(get F (Weights+448*B+4*33)))++t203)) /\
(Zlength t205=1*(Vmax-VL)) /\
(r204=(rv_vfmacc_vf_list VL r196 r108 (bits32(get F (Weights+448*B+4*34)))++t205)) /\
(Zlength t207=1*(Vmax-VL)) /\
(r206=(rv_vfmacc_vf_list VL r198 r108 (bits32(get F (Weights+448*B+4*35)))++t207)).

Definition b_merge_52 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r214 r216 r218 r220 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r200 r202 r204 r206 t209 t211 t213 t215 t217 t219 t221,
(b_merge_48 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r200 r202 r204 r206 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t209=1*(Vmax-VL)) /\
(r208=(rv_vmerge_vvm_list VL r0 r178 r22++t209)) /\
(Zlength t211=1*(Vmax-VL)) /\
(r210=(rv_vmerge_vvm_list VL r0 r179 r22++t211)) /\
(Zlength t213=1*(Vmax-VL)) /\
(r212=(rv_vmerge_vvm_list VL r0 r180 r22++t213)) /\
(Zlength t215=1*(Vmax-VL)) /\
(r214=(rv_vfmacc_vf_list VL r200 r134 (bits32(get F (Weights+448*B+4*44)))++t215)) /\
(Zlength t217=1*(Vmax-VL)) /\
(r216=(rv_vfmacc_vf_list VL r202 r134 (bits32(get F (Weights+448*B+4*45)))++t217)) /\
(Zlength t219=1*(Vmax-VL)) /\
(r218=(rv_vfmacc_vf_list VL r204 r134 (bits32(get F (Weights+448*B+4*46)))++t219)) /\
(Zlength t221=1*(Vmax-VL)) /\
(r220=(rv_vfmacc_vf_list VL r206 r134 (bits32(get F (Weights+448*B+4*47)))++t221)).

Definition b_merge_56 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r222 r224 r226 r228 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r214 r216 r218 r220 t223 t225 t227 t229,
(b_merge_52 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r214 r216 r218 r220 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t223=1*(Vmax-VL)) /\
(r222=(rv_vfmacc_vf_list VL r214 r136 (bits32(get F (Weights+448*B+4*56)))++t223)) /\
(Zlength t225=1*(Vmax-VL)) /\
(r224=(rv_vfmacc_vf_list VL r216 r136 (bits32(get F (Weights+448*B+4*57)))++t225)) /\
(Zlength t227=1*(Vmax-VL)) /\
(r226=(rv_vfmacc_vf_list VL r218 r136 (bits32(get F (Weights+448*B+4*58)))++t227)) /\
(Zlength t229=1*(Vmax-VL)) /\
(r228=(rv_vfmacc_vf_list VL r220 r136 (bits32(get F (Weights+448*B+4*59)))++t229)).

Definition b_merge_60 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r230 r232 r234 r236 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r222 r224 r226 r228 t231 t233 t235 t237,
(b_merge_56 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r222 r224 r226 r228 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t231=1*(Vmax-VL)) /\
(r230=(rv_vfmacc_vf_list VL r222 r138 (bits32(get F (Weights+448*B+4*68)))++t231)) /\
(Zlength t233=1*(Vmax-VL)) /\
(r232=(rv_vfmacc_vf_list VL r224 r138 (bits32(get F (Weights+448*B+4*69)))++t233)) /\
(Zlength t235=1*(Vmax-VL)) /\
(r234=(rv_vfmacc_vf_list VL r226 r138 (bits32(get F (Weights+448*B+4*70)))++t235)) /\
(Zlength t237=1*(Vmax-VL)) /\
(r236=(rv_vfmacc_vf_list VL r228 r138 (bits32(get F (Weights+448*B+4*71)))++t237)).

Definition b_merge_64 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r244 r246 r248 r250 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r230 r232 r234 r236 t239 t241 t243 t245 t247 t249 t251,
(b_merge_60 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r230 r232 r234 r236 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t239=1*(Vmax-VL)) /\
(r238=(rv_vmerge_vvm_list VL r0 r181 r30++t239)) /\
(Zlength t241=1*(Vmax-VL)) /\
(r240=(rv_vmerge_vvm_list VL r0 r182 r30++t241)) /\
(Zlength t243=1*(Vmax-VL)) /\
(r242=(rv_vmerge_vvm_list VL r0 r183 r30++t243)) /\
(Zlength t245=1*(Vmax-VL)) /\
(r244=(rv_vfmacc_vf_list VL r230 r158 (bits32(get F (Weights+448*B+4*80)))++t245)) /\
(Zlength t247=1*(Vmax-VL)) /\
(r246=(rv_vfmacc_vf_list VL r232 r158 (bits32(get F (Weights+448*B+4*81)))++t247)) /\
(Zlength t249=1*(Vmax-VL)) /\
(r248=(rv_vfmacc_vf_list VL r234 r158 (bits32(get F (Weights+448*B+4*82)))++t249)) /\
(Zlength t251=1*(Vmax-VL)) /\
(r250=(rv_vfmacc_vf_list VL r236 r158 (bits32(get F (Weights+448*B+4*83)))++t251)).

Definition b_merge_68 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r252 r254 r256 r258 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164:list Z) : Prop :=
exists r244 r246 r248 r250 t253 t255 t257 t259,
(b_merge_64 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r244 r246 r248 r250 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t253=1*(Vmax-VL)) /\
(r252=(rv_vfmacc_vf_list VL r244 r162 (bits32(get F (Weights+448*B+4*92)))++t253)) /\
(Zlength t255=1*(Vmax-VL)) /\
(r254=(rv_vfmacc_vf_list VL r246 r162 (bits32(get F (Weights+448*B+4*93)))++t255)) /\
(Zlength t257=1*(Vmax-VL)) /\
(r256=(rv_vfmacc_vf_list VL r248 r162 (bits32(get F (Weights+448*B+4*94)))++t257)) /\
(Zlength t259=1*(Vmax-VL)) /\
(r258=(rv_vfmacc_vf_list VL r250 r162 (bits32(get F (Weights+448*B+4*95)))++t259)).

Definition b_merge_72 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r272 r274 r276 r278 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r252 r254 r256 r258 t261 t263 t265 t267 t269 t271 t273 t275 t277 t279,
(b_merge_68 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r252 r254 r256 r258 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164) /\
(Zlength t261=1*(Vmax-VL)) /\
(r260=(rv_vfslide1down_vf_list VL r178 (bits32(get F (row_base Input Zero H N (2*Y-Top+2)-12+24*X+4*(6*VL+0))))++t261)) /\
(Zlength t263=1*(Vmax-VL)) /\
(r262=(rv_vmerge_vvm_list VL r0 r260 r38++t263)) /\
(Zlength t265=1*(Vmax-VL)) /\
(r264=(rv_vfslide1down_vf_list VL r179 (bits32(get F (row_base Input Zero H N (2*Y-Top+2)-12+24*X+4*(6*VL+1))))++t265)) /\
(Zlength t267=1*(Vmax-VL)) /\
(r266=(rv_vmerge_vvm_list VL r0 r264 r38++t267)) /\
(Zlength t269=1*(Vmax-VL)) /\
(r268=(rv_vfslide1down_vf_list VL r180 (bits32(get F (row_base Input Zero H N (2*Y-Top+2)-12+24*X+4*(6*VL+2))))++t269)) /\
(Zlength t271=1*(Vmax-VL)) /\
(r270=(rv_vmerge_vvm_list VL r0 r268 r38++t271)) /\
(Zlength t273=1*(Vmax-VL)) /\
(r272=(rv_vfmacc_vf_list VL r252 r166 (bits32(get F (Weights+448*B+4*104)))++t273)) /\
(Zlength t275=1*(Vmax-VL)) /\
(r274=(rv_vfmacc_vf_list VL r254 r166 (bits32(get F (Weights+448*B+4*105)))++t275)) /\
(Zlength t277=1*(Vmax-VL)) /\
(r276=(rv_vfmacc_vf_list VL r256 r166 (bits32(get F (Weights+448*B+4*106)))++t277)) /\
(Zlength t279=1*(Vmax-VL)) /\
(r278=(rv_vfmacc_vf_list VL r258 r166 (bits32(get F (Weights+448*B+4*107)))++t279)).

Definition b_merge_80 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r288 r292 r296 r300 r290 r294 r298 r302 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r10 r12 r14 r16 r176 r178 r179 r180 r181 r182 r183 r272 r274 r276 r278 t281 t289 t291 t293 t295 t297 t299 t301 t303,
(b_merge_72 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r272 r274 r276 r278 r10 r12 r14 r16 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r176 r178 r179 r180 r181 r182 r183 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t281=6*(Vmax-VL)) /\
(r280=(rv_vlseg6_list Vmax VL (sublist (6*X) (3*N+6) (snapshot F (row_base Input Zero H N (2*Y-Top+3)-12) (3*N+6))) t281)) /\
(r282=rv_vget_list Vmax 0 r280) /\
(r283=rv_vget_list Vmax 1 r280) /\
(r284=rv_vget_list Vmax 2 r280) /\
(r285=rv_vget_list Vmax 3 r280) /\
(r286=rv_vget_list Vmax 4 r280) /\
(r287=rv_vget_list Vmax 5 r280) /\
(Zlength t289=1*(Vmax-VL)) /\
(r288=(rv_vfmacc_vf_list VL r272 r208 (bits32(get F (Weights+448*B+4*12)))++t289)) /\
(Zlength t291=1*(Vmax-VL)) /\
(r290=(rv_vfmacc_vf_list VL r10 r208 (bits32(get F (Weights+448*B+4*4)))++t291)) /\
(Zlength t293=1*(Vmax-VL)) /\
(r292=(rv_vfmacc_vf_list VL r274 r208 (bits32(get F (Weights+448*B+4*13)))++t293)) /\
(Zlength t295=1*(Vmax-VL)) /\
(r294=(rv_vfmacc_vf_list VL r12 r208 (bits32(get F (Weights+448*B+4*5)))++t295)) /\
(Zlength t297=1*(Vmax-VL)) /\
(r296=(rv_vfmacc_vf_list VL r276 r208 (bits32(get F (Weights+448*B+4*14)))++t297)) /\
(Zlength t299=1*(Vmax-VL)) /\
(r298=(rv_vfmacc_vf_list VL r14 r208 (bits32(get F (Weights+448*B+4*6)))++t299)) /\
(Zlength t301=1*(Vmax-VL)) /\
(r300=(rv_vfmacc_vf_list VL r278 r208 (bits32(get F (Weights+448*B+4*15)))++t301)) /\
(Zlength t303=1*(Vmax-VL)) /\
(r302=(rv_vfmacc_vf_list VL r16 r208 (bits32(get F (Weights+448*B+4*7)))++t303)).

Definition b_merge_88 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r304 r308 r312 r316 r306 r310 r314 r318 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r288 r290 r292 r294 r296 r298 r300 r302 t305 t307 t309 t311 t313 t315 t317 t319,
(b_merge_80 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r288 r292 r296 r300 r290 r294 r298 r302 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t305=1*(Vmax-VL)) /\
(r304=(rv_vfmacc_vf_list VL r288 r210 (bits32(get F (Weights+448*B+4*24)))++t305)) /\
(Zlength t307=1*(Vmax-VL)) /\
(r306=(rv_vfmacc_vf_list VL r290 r210 (bits32(get F (Weights+448*B+4*16)))++t307)) /\
(Zlength t309=1*(Vmax-VL)) /\
(r308=(rv_vfmacc_vf_list VL r292 r210 (bits32(get F (Weights+448*B+4*25)))++t309)) /\
(Zlength t311=1*(Vmax-VL)) /\
(r310=(rv_vfmacc_vf_list VL r294 r210 (bits32(get F (Weights+448*B+4*17)))++t311)) /\
(Zlength t313=1*(Vmax-VL)) /\
(r312=(rv_vfmacc_vf_list VL r296 r210 (bits32(get F (Weights+448*B+4*26)))++t313)) /\
(Zlength t315=1*(Vmax-VL)) /\
(r314=(rv_vfmacc_vf_list VL r298 r210 (bits32(get F (Weights+448*B+4*18)))++t315)) /\
(Zlength t317=1*(Vmax-VL)) /\
(r316=(rv_vfmacc_vf_list VL r300 r210 (bits32(get F (Weights+448*B+4*27)))++t317)) /\
(Zlength t319=1*(Vmax-VL)) /\
(r318=(rv_vfmacc_vf_list VL r302 r210 (bits32(get F (Weights+448*B+4*19)))++t319)).

Definition b_merge_96 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r320 r324 r328 r332 r322 r326 r330 r334 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r304 r306 r308 r310 r312 r314 r316 r318 t321 t323 t325 t327 t329 t331 t333 t335,
(b_merge_88 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r304 r308 r312 r316 r306 r310 r314 r318 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t321=1*(Vmax-VL)) /\
(r320=(rv_vfmacc_vf_list VL r304 r212 (bits32(get F (Weights+448*B+4*36)))++t321)) /\
(Zlength t323=1*(Vmax-VL)) /\
(r322=(rv_vfmacc_vf_list VL r306 r212 (bits32(get F (Weights+448*B+4*28)))++t323)) /\
(Zlength t325=1*(Vmax-VL)) /\
(r324=(rv_vfmacc_vf_list VL r308 r212 (bits32(get F (Weights+448*B+4*37)))++t325)) /\
(Zlength t327=1*(Vmax-VL)) /\
(r326=(rv_vfmacc_vf_list VL r310 r212 (bits32(get F (Weights+448*B+4*29)))++t327)) /\
(Zlength t329=1*(Vmax-VL)) /\
(r328=(rv_vfmacc_vf_list VL r312 r212 (bits32(get F (Weights+448*B+4*38)))++t329)) /\
(Zlength t331=1*(Vmax-VL)) /\
(r330=(rv_vfmacc_vf_list VL r314 r212 (bits32(get F (Weights+448*B+4*30)))++t331)) /\
(Zlength t333=1*(Vmax-VL)) /\
(r332=(rv_vfmacc_vf_list VL r316 r212 (bits32(get F (Weights+448*B+4*39)))++t333)) /\
(Zlength t335=1*(Vmax-VL)) /\
(r334=(rv_vfmacc_vf_list VL r318 r212 (bits32(get F (Weights+448*B+4*31)))++t335)).

Definition b_merge_104 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r342 r346 r350 r354 r344 r348 r352 r356 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r320 r322 r324 r326 r328 r330 r332 r334 t337 t339 t341 t343 t345 t347 t349 t351 t353 t355 t357,
(b_merge_96 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r320 r324 r328 r332 r322 r326 r330 r334 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t337=1*(Vmax-VL)) /\
(r336=(rv_vmerge_vvm_list VL r0 r282 r22++t337)) /\
(Zlength t339=1*(Vmax-VL)) /\
(r338=(rv_vmerge_vvm_list VL r0 r283 r22++t339)) /\
(Zlength t341=1*(Vmax-VL)) /\
(r340=(rv_vmerge_vvm_list VL r0 r284 r22++t341)) /\
(Zlength t343=1*(Vmax-VL)) /\
(r342=(rv_vfmacc_vf_list VL r320 r238 (bits32(get F (Weights+448*B+4*48)))++t343)) /\
(Zlength t345=1*(Vmax-VL)) /\
(r344=(rv_vfmacc_vf_list VL r322 r238 (bits32(get F (Weights+448*B+4*40)))++t345)) /\
(Zlength t347=1*(Vmax-VL)) /\
(r346=(rv_vfmacc_vf_list VL r324 r238 (bits32(get F (Weights+448*B+4*49)))++t347)) /\
(Zlength t349=1*(Vmax-VL)) /\
(r348=(rv_vfmacc_vf_list VL r326 r238 (bits32(get F (Weights+448*B+4*41)))++t349)) /\
(Zlength t351=1*(Vmax-VL)) /\
(r350=(rv_vfmacc_vf_list VL r328 r238 (bits32(get F (Weights+448*B+4*50)))++t351)) /\
(Zlength t353=1*(Vmax-VL)) /\
(r352=(rv_vfmacc_vf_list VL r330 r238 (bits32(get F (Weights+448*B+4*42)))++t353)) /\
(Zlength t355=1*(Vmax-VL)) /\
(r354=(rv_vfmacc_vf_list VL r332 r238 (bits32(get F (Weights+448*B+4*51)))++t355)) /\
(Zlength t357=1*(Vmax-VL)) /\
(r356=(rv_vfmacc_vf_list VL r334 r238 (bits32(get F (Weights+448*B+4*43)))++t357)).

Definition b_merge_112 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r358 r362 r366 r370 r360 r364 r368 r372 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r342 r344 r346 r348 r350 r352 r354 r356 t359 t361 t363 t365 t367 t369 t371 t373,
(b_merge_104 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r342 r346 r350 r354 r344 r348 r352 r356 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t359=1*(Vmax-VL)) /\
(r358=(rv_vfmacc_vf_list VL r342 r240 (bits32(get F (Weights+448*B+4*60)))++t359)) /\
(Zlength t361=1*(Vmax-VL)) /\
(r360=(rv_vfmacc_vf_list VL r344 r240 (bits32(get F (Weights+448*B+4*52)))++t361)) /\
(Zlength t363=1*(Vmax-VL)) /\
(r362=(rv_vfmacc_vf_list VL r346 r240 (bits32(get F (Weights+448*B+4*61)))++t363)) /\
(Zlength t365=1*(Vmax-VL)) /\
(r364=(rv_vfmacc_vf_list VL r348 r240 (bits32(get F (Weights+448*B+4*53)))++t365)) /\
(Zlength t367=1*(Vmax-VL)) /\
(r366=(rv_vfmacc_vf_list VL r350 r240 (bits32(get F (Weights+448*B+4*62)))++t367)) /\
(Zlength t369=1*(Vmax-VL)) /\
(r368=(rv_vfmacc_vf_list VL r352 r240 (bits32(get F (Weights+448*B+4*54)))++t369)) /\
(Zlength t371=1*(Vmax-VL)) /\
(r370=(rv_vfmacc_vf_list VL r354 r240 (bits32(get F (Weights+448*B+4*63)))++t371)) /\
(Zlength t373=1*(Vmax-VL)) /\
(r372=(rv_vfmacc_vf_list VL r356 r240 (bits32(get F (Weights+448*B+4*55)))++t373)).

Definition b_merge_120 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r374 r378 r382 r386 r376 r380 r384 r388 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r358 r360 r362 r364 r366 r368 r370 r372 t375 t377 t379 t381 t383 t385 t387 t389,
(b_merge_112 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r358 r362 r366 r370 r360 r364 r368 r372 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t375=1*(Vmax-VL)) /\
(r374=(rv_vfmacc_vf_list VL r358 r242 (bits32(get F (Weights+448*B+4*72)))++t375)) /\
(Zlength t377=1*(Vmax-VL)) /\
(r376=(rv_vfmacc_vf_list VL r360 r242 (bits32(get F (Weights+448*B+4*64)))++t377)) /\
(Zlength t379=1*(Vmax-VL)) /\
(r378=(rv_vfmacc_vf_list VL r362 r242 (bits32(get F (Weights+448*B+4*73)))++t379)) /\
(Zlength t381=1*(Vmax-VL)) /\
(r380=(rv_vfmacc_vf_list VL r364 r242 (bits32(get F (Weights+448*B+4*65)))++t381)) /\
(Zlength t383=1*(Vmax-VL)) /\
(r382=(rv_vfmacc_vf_list VL r366 r242 (bits32(get F (Weights+448*B+4*74)))++t383)) /\
(Zlength t385=1*(Vmax-VL)) /\
(r384=(rv_vfmacc_vf_list VL r368 r242 (bits32(get F (Weights+448*B+4*66)))++t385)) /\
(Zlength t387=1*(Vmax-VL)) /\
(r386=(rv_vfmacc_vf_list VL r370 r242 (bits32(get F (Weights+448*B+4*75)))++t387)) /\
(Zlength t389=1*(Vmax-VL)) /\
(r388=(rv_vfmacc_vf_list VL r372 r242 (bits32(get F (Weights+448*B+4*67)))++t389)).

Definition b_merge_128 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r396 r400 r404 r408 r398 r402 r406 r410 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r374 r376 r378 r380 r382 r384 r386 r388 t391 t393 t395 t397 t399 t401 t403 t405 t407 t409 t411,
(b_merge_120 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r374 r378 r382 r386 r376 r380 r384 r388 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t391=1*(Vmax-VL)) /\
(r390=(rv_vmerge_vvm_list VL r0 r285 r30++t391)) /\
(Zlength t393=1*(Vmax-VL)) /\
(r392=(rv_vmerge_vvm_list VL r0 r286 r30++t393)) /\
(Zlength t395=1*(Vmax-VL)) /\
(r394=(rv_vmerge_vvm_list VL r0 r287 r30++t395)) /\
(Zlength t397=1*(Vmax-VL)) /\
(r396=(rv_vfmacc_vf_list VL r374 r262 (bits32(get F (Weights+448*B+4*84)))++t397)) /\
(Zlength t399=1*(Vmax-VL)) /\
(r398=(rv_vfmacc_vf_list VL r376 r262 (bits32(get F (Weights+448*B+4*76)))++t399)) /\
(Zlength t401=1*(Vmax-VL)) /\
(r400=(rv_vfmacc_vf_list VL r378 r262 (bits32(get F (Weights+448*B+4*85)))++t401)) /\
(Zlength t403=1*(Vmax-VL)) /\
(r402=(rv_vfmacc_vf_list VL r380 r262 (bits32(get F (Weights+448*B+4*77)))++t403)) /\
(Zlength t405=1*(Vmax-VL)) /\
(r404=(rv_vfmacc_vf_list VL r382 r262 (bits32(get F (Weights+448*B+4*86)))++t405)) /\
(Zlength t407=1*(Vmax-VL)) /\
(r406=(rv_vfmacc_vf_list VL r384 r262 (bits32(get F (Weights+448*B+4*78)))++t407)) /\
(Zlength t409=1*(Vmax-VL)) /\
(r408=(rv_vfmacc_vf_list VL r386 r262 (bits32(get F (Weights+448*B+4*87)))++t409)) /\
(Zlength t411=1*(Vmax-VL)) /\
(r410=(rv_vfmacc_vf_list VL r388 r262 (bits32(get F (Weights+448*B+4*79)))++t411)).

Definition b_merge_136 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r412 r416 r420 r424 r414 r418 r422 r426 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268:list Z) : Prop :=
exists r396 r398 r400 r402 r404 r406 r408 r410 t413 t415 t417 t419 t421 t423 t425 t427,
(b_merge_128 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r396 r400 r404 r408 r398 r402 r406 r410 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t413=1*(Vmax-VL)) /\
(r412=(rv_vfmacc_vf_list VL r396 r266 (bits32(get F (Weights+448*B+4*96)))++t413)) /\
(Zlength t415=1*(Vmax-VL)) /\
(r414=(rv_vfmacc_vf_list VL r398 r266 (bits32(get F (Weights+448*B+4*88)))++t415)) /\
(Zlength t417=1*(Vmax-VL)) /\
(r416=(rv_vfmacc_vf_list VL r400 r266 (bits32(get F (Weights+448*B+4*97)))++t417)) /\
(Zlength t419=1*(Vmax-VL)) /\
(r418=(rv_vfmacc_vf_list VL r402 r266 (bits32(get F (Weights+448*B+4*89)))++t419)) /\
(Zlength t421=1*(Vmax-VL)) /\
(r420=(rv_vfmacc_vf_list VL r404 r266 (bits32(get F (Weights+448*B+4*98)))++t421)) /\
(Zlength t423=1*(Vmax-VL)) /\
(r422=(rv_vfmacc_vf_list VL r406 r266 (bits32(get F (Weights+448*B+4*90)))++t423)) /\
(Zlength t425=1*(Vmax-VL)) /\
(r424=(rv_vfmacc_vf_list VL r408 r266 (bits32(get F (Weights+448*B+4*99)))++t425)) /\
(Zlength t427=1*(Vmax-VL)) /\
(r426=(rv_vfmacc_vf_list VL r410 r266 (bits32(get F (Weights+448*B+4*91)))++t427)).

Definition b_merge_144 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r442 r446 r450 r454 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r412 r414 r416 r418 r420 r422 r424 r426 t429 t431 t433 t435 t437 t439 t441 t443 t445 t447 t449 t451 t453 t455,
(b_merge_136 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r412 r416 r420 r424 r414 r418 r422 r426 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268) /\
(Zlength t429=1*(Vmax-VL)) /\
(r428=(rv_vfslide1down_vf_list VL r282 (bits32(get F (row_base Input Zero H N (2*Y-Top+3)-12+24*X+4*(6*VL+0))))++t429)) /\
(Zlength t431=1*(Vmax-VL)) /\
(r430=(rv_vmerge_vvm_list VL r0 r428 r38++t431)) /\
(Zlength t433=1*(Vmax-VL)) /\
(r432=(rv_vfslide1down_vf_list VL r283 (bits32(get F (row_base Input Zero H N (2*Y-Top+3)-12+24*X+4*(6*VL+1))))++t433)) /\
(Zlength t435=1*(Vmax-VL)) /\
(r434=(rv_vmerge_vvm_list VL r0 r432 r38++t435)) /\
(Zlength t437=1*(Vmax-VL)) /\
(r436=(rv_vfslide1down_vf_list VL r284 (bits32(get F (row_base Input Zero H N (2*Y-Top+3)-12+24*X+4*(6*VL+2))))++t437)) /\
(Zlength t439=1*(Vmax-VL)) /\
(r438=(rv_vmerge_vvm_list VL r0 r436 r38++t439)) /\
(Zlength t441=1*(Vmax-VL)) /\
(r440=(rv_vfmacc_vf_list VL r412 r270 (bits32(get F (Weights+448*B+4*108)))++t441)) /\
(Zlength t443=1*(Vmax-VL)) /\
(r442=(rv_vfmacc_vf_list VL r414 r270 (bits32(get F (Weights+448*B+4*100)))++t443)) /\
(Zlength t445=1*(Vmax-VL)) /\
(r444=(rv_vfmacc_vf_list VL r416 r270 (bits32(get F (Weights+448*B+4*109)))++t445)) /\
(Zlength t447=1*(Vmax-VL)) /\
(r446=(rv_vfmacc_vf_list VL r418 r270 (bits32(get F (Weights+448*B+4*101)))++t447)) /\
(Zlength t449=1*(Vmax-VL)) /\
(r448=(rv_vfmacc_vf_list VL r420 r270 (bits32(get F (Weights+448*B+4*110)))++t449)) /\
(Zlength t451=1*(Vmax-VL)) /\
(r450=(rv_vfmacc_vf_list VL r422 r270 (bits32(get F (Weights+448*B+4*102)))++t451)) /\
(Zlength t453=1*(Vmax-VL)) /\
(r452=(rv_vfmacc_vf_list VL r424 r270 (bits32(get F (Weights+448*B+4*111)))++t453)) /\
(Zlength t455=1*(Vmax-VL)) /\
(r454=(rv_vfmacc_vf_list VL r426 r270 (bits32(get F (Weights+448*B+4*103)))++t455)).

Definition b_merge_148 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r464 r466 r468 r470 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r280 r282 r283 r284 r285 r286 r287 r442 r446 r450 r454 t457 t465 t467 t469 t471,
(b_merge_144 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r442 r446 r450 r454 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r280 r282 r283 r284 r285 r286 r287 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t457=6*(Vmax-VL)) /\
(r456=(rv_vlseg6_list Vmax VL (sublist (6*X) (3*N+6) (snapshot F (row_base Input Zero H N (2*Y-Top+4)-12) (3*N+6))) t457)) /\
(r458=rv_vget_list Vmax 0 r456) /\
(r459=rv_vget_list Vmax 1 r456) /\
(r460=rv_vget_list Vmax 2 r456) /\
(r461=rv_vget_list Vmax 3 r456) /\
(r462=rv_vget_list Vmax 4 r456) /\
(r463=rv_vget_list Vmax 5 r456) /\
(Zlength t465=1*(Vmax-VL)) /\
(r464=(rv_vfmacc_vf_list VL r442 r336 (bits32(get F (Weights+448*B+4*8)))++t465)) /\
(Zlength t467=1*(Vmax-VL)) /\
(r466=(rv_vfmacc_vf_list VL r446 r336 (bits32(get F (Weights+448*B+4*9)))++t467)) /\
(Zlength t469=1*(Vmax-VL)) /\
(r468=(rv_vfmacc_vf_list VL r450 r336 (bits32(get F (Weights+448*B+4*10)))++t469)) /\
(Zlength t471=1*(Vmax-VL)) /\
(r470=(rv_vfmacc_vf_list VL r454 r336 (bits32(get F (Weights+448*B+4*11)))++t471)).

Definition b_merge_152 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r472 r474 r476 r478 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r464 r466 r468 r470 t473 t475 t477 t479,
(b_merge_148 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r464 r466 r468 r470 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t473=1*(Vmax-VL)) /\
(r472=(rv_vfmacc_vf_list VL r464 r338 (bits32(get F (Weights+448*B+4*20)))++t473)) /\
(Zlength t475=1*(Vmax-VL)) /\
(r474=(rv_vfmacc_vf_list VL r466 r338 (bits32(get F (Weights+448*B+4*21)))++t475)) /\
(Zlength t477=1*(Vmax-VL)) /\
(r476=(rv_vfmacc_vf_list VL r468 r338 (bits32(get F (Weights+448*B+4*22)))++t477)) /\
(Zlength t479=1*(Vmax-VL)) /\
(r478=(rv_vfmacc_vf_list VL r470 r338 (bits32(get F (Weights+448*B+4*23)))++t479)).

Definition b_merge_156 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r480 r482 r484 r486 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r472 r474 r476 r478 t481 t483 t485 t487,
(b_merge_152 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r472 r474 r476 r478 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t481=1*(Vmax-VL)) /\
(r480=(rv_vfmacc_vf_list VL r472 r340 (bits32(get F (Weights+448*B+4*32)))++t481)) /\
(Zlength t483=1*(Vmax-VL)) /\
(r482=(rv_vfmacc_vf_list VL r474 r340 (bits32(get F (Weights+448*B+4*33)))++t483)) /\
(Zlength t485=1*(Vmax-VL)) /\
(r484=(rv_vfmacc_vf_list VL r476 r340 (bits32(get F (Weights+448*B+4*34)))++t485)) /\
(Zlength t487=1*(Vmax-VL)) /\
(r486=(rv_vfmacc_vf_list VL r478 r340 (bits32(get F (Weights+448*B+4*35)))++t487)).

Definition b_merge_160 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r494 r496 r498 r500 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r480 r482 r484 r486 t489 t491 t493 t495 t497 t499 t501,
(b_merge_156 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r480 r482 r484 r486 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t489=1*(Vmax-VL)) /\
(r488=(rv_vmerge_vvm_list VL r0 r458 r22++t489)) /\
(Zlength t491=1*(Vmax-VL)) /\
(r490=(rv_vmerge_vvm_list VL r0 r459 r22++t491)) /\
(Zlength t493=1*(Vmax-VL)) /\
(r492=(rv_vmerge_vvm_list VL r0 r460 r22++t493)) /\
(Zlength t495=1*(Vmax-VL)) /\
(r494=(rv_vfmacc_vf_list VL r480 r390 (bits32(get F (Weights+448*B+4*44)))++t495)) /\
(Zlength t497=1*(Vmax-VL)) /\
(r496=(rv_vfmacc_vf_list VL r482 r390 (bits32(get F (Weights+448*B+4*45)))++t497)) /\
(Zlength t499=1*(Vmax-VL)) /\
(r498=(rv_vfmacc_vf_list VL r484 r390 (bits32(get F (Weights+448*B+4*46)))++t499)) /\
(Zlength t501=1*(Vmax-VL)) /\
(r500=(rv_vfmacc_vf_list VL r486 r390 (bits32(get F (Weights+448*B+4*47)))++t501)).

Definition b_merge_164 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r502 r504 r506 r508 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r494 r496 r498 r500 t503 t505 t507 t509,
(b_merge_160 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r494 r496 r498 r500 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t503=1*(Vmax-VL)) /\
(r502=(rv_vfmacc_vf_list VL r494 r392 (bits32(get F (Weights+448*B+4*56)))++t503)) /\
(Zlength t505=1*(Vmax-VL)) /\
(r504=(rv_vfmacc_vf_list VL r496 r392 (bits32(get F (Weights+448*B+4*57)))++t505)) /\
(Zlength t507=1*(Vmax-VL)) /\
(r506=(rv_vfmacc_vf_list VL r498 r392 (bits32(get F (Weights+448*B+4*58)))++t507)) /\
(Zlength t509=1*(Vmax-VL)) /\
(r508=(rv_vfmacc_vf_list VL r500 r392 (bits32(get F (Weights+448*B+4*59)))++t509)).

Definition b_merge_168 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r510 r512 r514 r516 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r502 r504 r506 r508 t511 t513 t515 t517,
(b_merge_164 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r502 r504 r506 r508 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t511=1*(Vmax-VL)) /\
(r510=(rv_vfmacc_vf_list VL r502 r394 (bits32(get F (Weights+448*B+4*68)))++t511)) /\
(Zlength t513=1*(Vmax-VL)) /\
(r512=(rv_vfmacc_vf_list VL r504 r394 (bits32(get F (Weights+448*B+4*69)))++t513)) /\
(Zlength t515=1*(Vmax-VL)) /\
(r514=(rv_vfmacc_vf_list VL r506 r394 (bits32(get F (Weights+448*B+4*70)))++t515)) /\
(Zlength t517=1*(Vmax-VL)) /\
(r516=(rv_vfmacc_vf_list VL r508 r394 (bits32(get F (Weights+448*B+4*71)))++t517)).

Definition b_merge_172 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r524 r526 r528 r530 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r510 r512 r514 r516 t519 t521 t523 t525 t527 t529 t531,
(b_merge_168 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r510 r512 r514 r516 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t519=1*(Vmax-VL)) /\
(r518=(rv_vmerge_vvm_list VL r0 r461 r30++t519)) /\
(Zlength t521=1*(Vmax-VL)) /\
(r520=(rv_vmerge_vvm_list VL r0 r462 r30++t521)) /\
(Zlength t523=1*(Vmax-VL)) /\
(r522=(rv_vmerge_vvm_list VL r0 r463 r30++t523)) /\
(Zlength t525=1*(Vmax-VL)) /\
(r524=(rv_vfmacc_vf_list VL r510 r430 (bits32(get F (Weights+448*B+4*80)))++t525)) /\
(Zlength t527=1*(Vmax-VL)) /\
(r526=(rv_vfmacc_vf_list VL r512 r430 (bits32(get F (Weights+448*B+4*81)))++t527)) /\
(Zlength t529=1*(Vmax-VL)) /\
(r528=(rv_vfmacc_vf_list VL r514 r430 (bits32(get F (Weights+448*B+4*82)))++t529)) /\
(Zlength t531=1*(Vmax-VL)) /\
(r530=(rv_vfmacc_vf_list VL r516 r430 (bits32(get F (Weights+448*B+4*83)))++t531)).

Definition b_merge_176 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r532 r534 r536 r538 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436:list Z) : Prop :=
exists r524 r526 r528 r530 t533 t535 t537 t539,
(b_merge_172 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r524 r526 r528 r530 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t533=1*(Vmax-VL)) /\
(r532=(rv_vfmacc_vf_list VL r524 r434 (bits32(get F (Weights+448*B+4*92)))++t533)) /\
(Zlength t535=1*(Vmax-VL)) /\
(r534=(rv_vfmacc_vf_list VL r526 r434 (bits32(get F (Weights+448*B+4*93)))++t535)) /\
(Zlength t537=1*(Vmax-VL)) /\
(r536=(rv_vfmacc_vf_list VL r528 r434 (bits32(get F (Weights+448*B+4*94)))++t537)) /\
(Zlength t539=1*(Vmax-VL)) /\
(r538=(rv_vfmacc_vf_list VL r530 r434 (bits32(get F (Weights+448*B+4*95)))++t539)).

Definition b_merge_180 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r552 r554 r556 r558 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r532 r534 r536 r538 t541 t543 t545 t547 t549 t551 t553 t555 t557 t559,
(b_merge_176 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r532 r534 r536 r538 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436) /\
(Zlength t541=1*(Vmax-VL)) /\
(r540=(rv_vfslide1down_vf_list VL r458 (bits32(get F (row_base Input Zero H N (2*Y-Top+4)-12+24*X+4*(6*VL+0))))++t541)) /\
(Zlength t543=1*(Vmax-VL)) /\
(r542=(rv_vmerge_vvm_list VL r0 r540 r38++t543)) /\
(Zlength t545=1*(Vmax-VL)) /\
(r544=(rv_vfslide1down_vf_list VL r459 (bits32(get F (row_base Input Zero H N (2*Y-Top+4)-12+24*X+4*(6*VL+1))))++t545)) /\
(Zlength t547=1*(Vmax-VL)) /\
(r546=(rv_vmerge_vvm_list VL r0 r544 r38++t547)) /\
(Zlength t549=1*(Vmax-VL)) /\
(r548=(rv_vfslide1down_vf_list VL r460 (bits32(get F (row_base Input Zero H N (2*Y-Top+4)-12+24*X+4*(6*VL+2))))++t549)) /\
(Zlength t551=1*(Vmax-VL)) /\
(r550=(rv_vmerge_vvm_list VL r0 r548 r38++t551)) /\
(Zlength t553=1*(Vmax-VL)) /\
(r552=(rv_vfmacc_vf_list VL r532 r438 (bits32(get F (Weights+448*B+4*104)))++t553)) /\
(Zlength t555=1*(Vmax-VL)) /\
(r554=(rv_vfmacc_vf_list VL r534 r438 (bits32(get F (Weights+448*B+4*105)))++t555)) /\
(Zlength t557=1*(Vmax-VL)) /\
(r556=(rv_vfmacc_vf_list VL r536 r438 (bits32(get F (Weights+448*B+4*106)))++t557)) /\
(Zlength t559=1*(Vmax-VL)) /\
(r558=(rv_vfmacc_vf_list VL r538 r438 (bits32(get F (Weights+448*B+4*107)))++t559)).

Definition b_merge_184 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r560 r562 r564 r566 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r552 r554 r556 r558 t561 t563 t565 t567,
(b_merge_180 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r552 r554 r556 r558 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t561=1*(Vmax-VL)) /\
(r560=(rv_vfmacc_vf_list VL r552 r488 (bits32(get F (Weights+448*B+4*12)))++t561)) /\
(Zlength t563=1*(Vmax-VL)) /\
(r562=(rv_vfmacc_vf_list VL r554 r488 (bits32(get F (Weights+448*B+4*13)))++t563)) /\
(Zlength t565=1*(Vmax-VL)) /\
(r564=(rv_vfmacc_vf_list VL r556 r488 (bits32(get F (Weights+448*B+4*14)))++t565)) /\
(Zlength t567=1*(Vmax-VL)) /\
(r566=(rv_vfmacc_vf_list VL r558 r488 (bits32(get F (Weights+448*B+4*15)))++t567)).

Definition b_merge_188 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r568 r570 r572 r574 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r560 r562 r564 r566 t569 t571 t573 t575,
(b_merge_184 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r560 r562 r564 r566 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t569=1*(Vmax-VL)) /\
(r568=(rv_vfmacc_vf_list VL r560 r490 (bits32(get F (Weights+448*B+4*24)))++t569)) /\
(Zlength t571=1*(Vmax-VL)) /\
(r570=(rv_vfmacc_vf_list VL r562 r490 (bits32(get F (Weights+448*B+4*25)))++t571)) /\
(Zlength t573=1*(Vmax-VL)) /\
(r572=(rv_vfmacc_vf_list VL r564 r490 (bits32(get F (Weights+448*B+4*26)))++t573)) /\
(Zlength t575=1*(Vmax-VL)) /\
(r574=(rv_vfmacc_vf_list VL r566 r490 (bits32(get F (Weights+448*B+4*27)))++t575)).

Definition b_merge_192 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r576 r578 r580 r582 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r568 r570 r572 r574 t577 t579 t581 t583,
(b_merge_188 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r568 r570 r572 r574 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t577=1*(Vmax-VL)) /\
(r576=(rv_vfmacc_vf_list VL r568 r492 (bits32(get F (Weights+448*B+4*36)))++t577)) /\
(Zlength t579=1*(Vmax-VL)) /\
(r578=(rv_vfmacc_vf_list VL r570 r492 (bits32(get F (Weights+448*B+4*37)))++t579)) /\
(Zlength t581=1*(Vmax-VL)) /\
(r580=(rv_vfmacc_vf_list VL r572 r492 (bits32(get F (Weights+448*B+4*38)))++t581)) /\
(Zlength t583=1*(Vmax-VL)) /\
(r582=(rv_vfmacc_vf_list VL r574 r492 (bits32(get F (Weights+448*B+4*39)))++t583)).

Definition b_merge_196 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r584 r586 r588 r590 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r576 r578 r580 r582 t585 t587 t589 t591,
(b_merge_192 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r576 r578 r580 r582 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t585=1*(Vmax-VL)) /\
(r584=(rv_vfmacc_vf_list VL r576 r518 (bits32(get F (Weights+448*B+4*48)))++t585)) /\
(Zlength t587=1*(Vmax-VL)) /\
(r586=(rv_vfmacc_vf_list VL r578 r518 (bits32(get F (Weights+448*B+4*49)))++t587)) /\
(Zlength t589=1*(Vmax-VL)) /\
(r588=(rv_vfmacc_vf_list VL r580 r518 (bits32(get F (Weights+448*B+4*50)))++t589)) /\
(Zlength t591=1*(Vmax-VL)) /\
(r590=(rv_vfmacc_vf_list VL r582 r518 (bits32(get F (Weights+448*B+4*51)))++t591)).

Definition b_merge_200 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r592 r594 r596 r598 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r584 r586 r588 r590 t593 t595 t597 t599,
(b_merge_196 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r584 r586 r588 r590 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t593=1*(Vmax-VL)) /\
(r592=(rv_vfmacc_vf_list VL r584 r520 (bits32(get F (Weights+448*B+4*60)))++t593)) /\
(Zlength t595=1*(Vmax-VL)) /\
(r594=(rv_vfmacc_vf_list VL r586 r520 (bits32(get F (Weights+448*B+4*61)))++t595)) /\
(Zlength t597=1*(Vmax-VL)) /\
(r596=(rv_vfmacc_vf_list VL r588 r520 (bits32(get F (Weights+448*B+4*62)))++t597)) /\
(Zlength t599=1*(Vmax-VL)) /\
(r598=(rv_vfmacc_vf_list VL r590 r520 (bits32(get F (Weights+448*B+4*63)))++t599)).

Definition b_merge_204 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r600 r602 r604 r606 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r592 r594 r596 r598 t601 t603 t605 t607,
(b_merge_200 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r592 r594 r596 r598 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t601=1*(Vmax-VL)) /\
(r600=(rv_vfmacc_vf_list VL r592 r522 (bits32(get F (Weights+448*B+4*72)))++t601)) /\
(Zlength t603=1*(Vmax-VL)) /\
(r602=(rv_vfmacc_vf_list VL r594 r522 (bits32(get F (Weights+448*B+4*73)))++t603)) /\
(Zlength t605=1*(Vmax-VL)) /\
(r604=(rv_vfmacc_vf_list VL r596 r522 (bits32(get F (Weights+448*B+4*74)))++t605)) /\
(Zlength t607=1*(Vmax-VL)) /\
(r606=(rv_vfmacc_vf_list VL r598 r522 (bits32(get F (Weights+448*B+4*75)))++t607)).

Definition b_merge_208 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r608 r610 r612 r614 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r600 r602 r604 r606 t609 t611 t613 t615,
(b_merge_204 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r600 r602 r604 r606 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t609=1*(Vmax-VL)) /\
(r608=(rv_vfmacc_vf_list VL r600 r542 (bits32(get F (Weights+448*B+4*84)))++t609)) /\
(Zlength t611=1*(Vmax-VL)) /\
(r610=(rv_vfmacc_vf_list VL r602 r542 (bits32(get F (Weights+448*B+4*85)))++t611)) /\
(Zlength t613=1*(Vmax-VL)) /\
(r612=(rv_vfmacc_vf_list VL r604 r542 (bits32(get F (Weights+448*B+4*86)))++t613)) /\
(Zlength t615=1*(Vmax-VL)) /\
(r614=(rv_vfmacc_vf_list VL r606 r542 (bits32(get F (Weights+448*B+4*87)))++t615)).

Definition b_merge_212 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r616 r618 r620 r622 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r608 r610 r612 r614 t617 t619 t621 t623,
(b_merge_208 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r608 r610 r612 r614 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t617=1*(Vmax-VL)) /\
(r616=(rv_vfmacc_vf_list VL r608 r546 (bits32(get F (Weights+448*B+4*96)))++t617)) /\
(Zlength t619=1*(Vmax-VL)) /\
(r618=(rv_vfmacc_vf_list VL r610 r546 (bits32(get F (Weights+448*B+4*97)))++t619)) /\
(Zlength t621=1*(Vmax-VL)) /\
(r620=(rv_vfmacc_vf_list VL r612 r546 (bits32(get F (Weights+448*B+4*98)))++t621)) /\
(Zlength t623=1*(Vmax-VL)) /\
(r622=(rv_vfmacc_vf_list VL r614 r546 (bits32(get F (Weights+448*B+4*99)))++t623)).

Definition b_merge_216 (F:ROMap) (Input Zero Weights H N Top Y B X VL Vmax:Z) (IX:list Z) (r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z) : Prop :=
exists r616 r618 r620 r622 t625 t627 t629 t631,
(b_merge_212 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r616 r618 r620 r622 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548) /\
(Zlength t625=1*(Vmax-VL)) /\
(r624=(rv_vfmacc_vf_list VL r616 r550 (bits32(get F (Weights+448*B+4*108)))++t625)) /\
(Zlength t627=1*(Vmax-VL)) /\
(r626=(rv_vfmacc_vf_list VL r618 r550 (bits32(get F (Weights+448*B+4*109)))++t627)) /\
(Zlength t629=1*(Vmax-VL)) /\
(r628=(rv_vfmacc_vf_list VL r620 r550 (bits32(get F (Weights+448*B+4*110)))++t629)) /\
(Zlength t631=1*(Vmax-VL)) /\
(r630=(rv_vfmacc_vf_list VL r622 r550 (bits32(get F (Weights+448*B+4*111)))++t631)).
