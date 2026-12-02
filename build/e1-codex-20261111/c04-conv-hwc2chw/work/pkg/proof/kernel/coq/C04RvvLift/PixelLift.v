(* The original FMA order is exactly the frozen B functional model. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Rvv Require Import InputFacts.
From C04RvvLift Require Import Lift.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque rv_ffma rv_fmax rv_fmin.
Lemma pixel_raw_0_0 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r440 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top Y(X+j)B 0)order_B
 (bits32(get F(Weights+4*(112*B+0)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r2 sem_r48 sem_r50 sem_r52 sem_r54 sem_r56 sem_r58 sem_r62 sem_r66 sem_r70 sem_r80 sem_r88 sem_r96 sem_r104 sem_r106 sem_r108 sem_r110 sem_r118 sem_r126 sem_r134 sem_r136 sem_r138 sem_r140 sem_r148 sem_r158 sem_r162 sem_r166 sem_r168 sem_r184 sem_r192 sem_r200 sem_r208 sem_r210 sem_r212 sem_r214 sem_r222 sem_r230 sem_r238 sem_r240 sem_r242 sem_r244 sem_r252 sem_r262 sem_r266 sem_r270 sem_r272 sem_r288 sem_r304 sem_r320 sem_r342 sem_r358 sem_r374 sem_r396 sem_r412 sem_r440].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+0))with(Weights+448*B+4*4)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+0))with(Weights+448*B+4*16)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+0))with(Weights+448*B+4*28)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+0))with(Weights+448*B+4*40)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+0))with(Weights+448*B+4*52)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+0))with(Weights+448*B+4*64)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+0))with(Weights+448*B+4*76)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+0))with(Weights+448*B+4*88)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+0))with(Weights+448*B+4*100)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+0))with(Weights+448*B+4*8)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+0))with(Weights+448*B+4*20)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+0))with(Weights+448*B+4*32)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+0))with(Weights+448*B+4*44)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+0))with(Weights+448*B+4*56)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+0))with(Weights+448*B+4*68)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+0))with(Weights+448*B+4*80)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+0))with(Weights+448*B+4*92)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+0))with(Weights+448*B+4*104)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+0))with(Weights+448*B+4*12)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+0))with(Weights+448*B+4*24)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+0))with(Weights+448*B+4*36)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+0))with(Weights+448*B+4*48)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+0))with(Weights+448*B+4*60)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+0))with(Weights+448*B+4*72)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+0))with(Weights+448*B+4*84)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+0))with(Weights+448*B+4*96)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+0))with(Weights+448*B+4*108)by ring.
replace(Weights+4*(112*B+0))with(Weights+448*B+4*0)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_0_0.

Lemma pixel_raw_0_1 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r444 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top Y(X+j)B 1)order_B
 (bits32(get F(Weights+4*(112*B+1)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r4 sem_r48 sem_r50 sem_r52 sem_r54 sem_r56 sem_r58 sem_r62 sem_r66 sem_r70 sem_r82 sem_r90 sem_r98 sem_r104 sem_r106 sem_r108 sem_r112 sem_r120 sem_r128 sem_r134 sem_r136 sem_r138 sem_r142 sem_r150 sem_r158 sem_r162 sem_r166 sem_r170 sem_r186 sem_r194 sem_r202 sem_r208 sem_r210 sem_r212 sem_r216 sem_r224 sem_r232 sem_r238 sem_r240 sem_r242 sem_r246 sem_r254 sem_r262 sem_r266 sem_r270 sem_r274 sem_r292 sem_r308 sem_r324 sem_r346 sem_r362 sem_r378 sem_r400 sem_r416 sem_r444].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+1))with(Weights+448*B+4*5)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+1))with(Weights+448*B+4*17)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+1))with(Weights+448*B+4*29)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+1))with(Weights+448*B+4*41)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+1))with(Weights+448*B+4*53)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+1))with(Weights+448*B+4*65)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+1))with(Weights+448*B+4*77)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+1))with(Weights+448*B+4*89)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+1))with(Weights+448*B+4*101)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+1))with(Weights+448*B+4*9)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+1))with(Weights+448*B+4*21)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+1))with(Weights+448*B+4*33)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+1))with(Weights+448*B+4*45)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+1))with(Weights+448*B+4*57)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+1))with(Weights+448*B+4*69)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+1))with(Weights+448*B+4*81)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+1))with(Weights+448*B+4*93)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+1))with(Weights+448*B+4*105)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+1))with(Weights+448*B+4*13)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+1))with(Weights+448*B+4*25)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+1))with(Weights+448*B+4*37)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+1))with(Weights+448*B+4*49)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+1))with(Weights+448*B+4*61)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+1))with(Weights+448*B+4*73)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+1))with(Weights+448*B+4*85)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+1))with(Weights+448*B+4*97)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+1))with(Weights+448*B+4*109)by ring.
replace(Weights+4*(112*B+1))with(Weights+448*B+4*1)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_0_1.

Lemma pixel_raw_0_2 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r448 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top Y(X+j)B 2)order_B
 (bits32(get F(Weights+4*(112*B+2)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r6 sem_r48 sem_r50 sem_r52 sem_r54 sem_r56 sem_r58 sem_r62 sem_r66 sem_r70 sem_r84 sem_r92 sem_r100 sem_r104 sem_r106 sem_r108 sem_r114 sem_r122 sem_r130 sem_r134 sem_r136 sem_r138 sem_r144 sem_r152 sem_r158 sem_r162 sem_r166 sem_r172 sem_r188 sem_r196 sem_r204 sem_r208 sem_r210 sem_r212 sem_r218 sem_r226 sem_r234 sem_r238 sem_r240 sem_r242 sem_r248 sem_r256 sem_r262 sem_r266 sem_r270 sem_r276 sem_r296 sem_r312 sem_r328 sem_r350 sem_r366 sem_r382 sem_r404 sem_r420 sem_r448].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+2))with(Weights+448*B+4*6)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+2))with(Weights+448*B+4*18)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+2))with(Weights+448*B+4*30)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+2))with(Weights+448*B+4*42)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+2))with(Weights+448*B+4*54)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+2))with(Weights+448*B+4*66)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+2))with(Weights+448*B+4*78)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+2))with(Weights+448*B+4*90)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+2))with(Weights+448*B+4*102)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+2))with(Weights+448*B+4*10)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+2))with(Weights+448*B+4*22)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+2))with(Weights+448*B+4*34)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+2))with(Weights+448*B+4*46)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+2))with(Weights+448*B+4*58)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+2))with(Weights+448*B+4*70)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+2))with(Weights+448*B+4*82)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+2))with(Weights+448*B+4*94)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+2))with(Weights+448*B+4*106)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+2))with(Weights+448*B+4*14)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+2))with(Weights+448*B+4*26)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+2))with(Weights+448*B+4*38)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+2))with(Weights+448*B+4*50)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+2))with(Weights+448*B+4*62)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+2))with(Weights+448*B+4*74)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+2))with(Weights+448*B+4*86)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+2))with(Weights+448*B+4*98)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+2))with(Weights+448*B+4*110)by ring.
replace(Weights+4*(112*B+2))with(Weights+448*B+4*2)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_0_2.

Lemma pixel_raw_0_3 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r452 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top Y(X+j)B 3)order_B
 (bits32(get F(Weights+4*(112*B+3)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r8 sem_r48 sem_r50 sem_r52 sem_r54 sem_r56 sem_r58 sem_r62 sem_r66 sem_r70 sem_r86 sem_r94 sem_r102 sem_r104 sem_r106 sem_r108 sem_r116 sem_r124 sem_r132 sem_r134 sem_r136 sem_r138 sem_r146 sem_r154 sem_r158 sem_r162 sem_r166 sem_r174 sem_r190 sem_r198 sem_r206 sem_r208 sem_r210 sem_r212 sem_r220 sem_r228 sem_r236 sem_r238 sem_r240 sem_r242 sem_r250 sem_r258 sem_r262 sem_r266 sem_r270 sem_r278 sem_r300 sem_r316 sem_r332 sem_r354 sem_r370 sem_r386 sem_r408 sem_r424 sem_r452].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+3))with(Weights+448*B+4*7)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+3))with(Weights+448*B+4*19)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+3))with(Weights+448*B+4*31)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+3))with(Weights+448*B+4*43)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+3))with(Weights+448*B+4*55)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+3))with(Weights+448*B+4*67)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+3))with(Weights+448*B+4*79)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+3))with(Weights+448*B+4*91)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+3))with(Weights+448*B+4*103)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+3))with(Weights+448*B+4*11)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+3))with(Weights+448*B+4*23)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+3))with(Weights+448*B+4*35)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+3))with(Weights+448*B+4*47)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+3))with(Weights+448*B+4*59)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+3))with(Weights+448*B+4*71)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+3))with(Weights+448*B+4*83)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+3))with(Weights+448*B+4*95)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+3))with(Weights+448*B+4*107)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+3))with(Weights+448*B+4*15)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+3))with(Weights+448*B+4*27)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+3))with(Weights+448*B+4*39)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+3))with(Weights+448*B+4*51)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+3))with(Weights+448*B+4*63)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+3))with(Weights+448*B+4*75)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+3))with(Weights+448*B+4*87)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+3))with(Weights+448*B+4*99)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+3))with(Weights+448*B+4*111)by ring.
replace(Weights+4*(112*B+3))with(Weights+448*B+4*3)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_0_3.

Lemma pixel_raw_1_0 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r624 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top (Y+1)(X+j)B 0)order_B
 (bits32(get F(Weights+4*(112*B+0)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r10 sem_r208 sem_r210 sem_r212 sem_r238 sem_r240 sem_r242 sem_r262 sem_r266 sem_r270 sem_r290 sem_r306 sem_r322 sem_r336 sem_r338 sem_r340 sem_r344 sem_r360 sem_r376 sem_r390 sem_r392 sem_r394 sem_r398 sem_r414 sem_r430 sem_r434 sem_r438 sem_r442 sem_r464 sem_r472 sem_r480 sem_r488 sem_r490 sem_r492 sem_r494 sem_r502 sem_r510 sem_r518 sem_r520 sem_r522 sem_r524 sem_r532 sem_r542 sem_r546 sem_r550 sem_r552 sem_r560 sem_r568 sem_r576 sem_r584 sem_r592 sem_r600 sem_r608 sem_r616 sem_r624].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(2*(Y+1)-Top+0)with(2*Y-Top+2)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+0))with(Weights+448*B+4*4)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+0))with(Weights+448*B+4*16)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+0))with(Weights+448*B+4*28)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+0))with(Weights+448*B+4*40)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+0))with(Weights+448*B+4*52)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+0))with(Weights+448*B+4*64)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+0))with(Weights+448*B+4*76)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+0))with(Weights+448*B+4*88)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+0))with(Weights+448*B+4*100)by ring.
replace(2*(Y+1)-Top+1)with(2*Y-Top+3)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+0))with(Weights+448*B+4*8)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+0))with(Weights+448*B+4*20)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+0))with(Weights+448*B+4*32)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+0))with(Weights+448*B+4*44)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+0))with(Weights+448*B+4*56)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+0))with(Weights+448*B+4*68)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+0))with(Weights+448*B+4*80)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+0))with(Weights+448*B+4*92)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+0))with(Weights+448*B+4*104)by ring.
replace(2*(Y+1)-Top+2)with(2*Y-Top+4)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+0))with(Weights+448*B+4*12)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+0))with(Weights+448*B+4*24)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+0))with(Weights+448*B+4*36)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+0))with(Weights+448*B+4*48)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+0))with(Weights+448*B+4*60)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+0))with(Weights+448*B+4*72)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+0))with(Weights+448*B+4*84)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+0))with(Weights+448*B+4*96)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+0))with(Weights+448*B+4*108)by ring.
replace(Weights+4*(112*B+0))with(Weights+448*B+4*0)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_1_0.

Lemma pixel_raw_1_1 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r626 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top (Y+1)(X+j)B 1)order_B
 (bits32(get F(Weights+4*(112*B+1)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r12 sem_r208 sem_r210 sem_r212 sem_r238 sem_r240 sem_r242 sem_r262 sem_r266 sem_r270 sem_r294 sem_r310 sem_r326 sem_r336 sem_r338 sem_r340 sem_r348 sem_r364 sem_r380 sem_r390 sem_r392 sem_r394 sem_r402 sem_r418 sem_r430 sem_r434 sem_r438 sem_r446 sem_r466 sem_r474 sem_r482 sem_r488 sem_r490 sem_r492 sem_r496 sem_r504 sem_r512 sem_r518 sem_r520 sem_r522 sem_r526 sem_r534 sem_r542 sem_r546 sem_r550 sem_r554 sem_r562 sem_r570 sem_r578 sem_r586 sem_r594 sem_r602 sem_r610 sem_r618 sem_r626].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(2*(Y+1)-Top+0)with(2*Y-Top+2)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+1))with(Weights+448*B+4*5)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+1))with(Weights+448*B+4*17)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+1))with(Weights+448*B+4*29)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+1))with(Weights+448*B+4*41)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+1))with(Weights+448*B+4*53)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+1))with(Weights+448*B+4*65)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+1))with(Weights+448*B+4*77)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+1))with(Weights+448*B+4*89)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+1))with(Weights+448*B+4*101)by ring.
replace(2*(Y+1)-Top+1)with(2*Y-Top+3)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+1))with(Weights+448*B+4*9)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+1))with(Weights+448*B+4*21)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+1))with(Weights+448*B+4*33)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+1))with(Weights+448*B+4*45)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+1))with(Weights+448*B+4*57)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+1))with(Weights+448*B+4*69)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+1))with(Weights+448*B+4*81)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+1))with(Weights+448*B+4*93)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+1))with(Weights+448*B+4*105)by ring.
replace(2*(Y+1)-Top+2)with(2*Y-Top+4)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+1))with(Weights+448*B+4*13)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+1))with(Weights+448*B+4*25)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+1))with(Weights+448*B+4*37)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+1))with(Weights+448*B+4*49)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+1))with(Weights+448*B+4*61)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+1))with(Weights+448*B+4*73)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+1))with(Weights+448*B+4*85)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+1))with(Weights+448*B+4*97)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+1))with(Weights+448*B+4*109)by ring.
replace(Weights+4*(112*B+1))with(Weights+448*B+4*1)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_1_1.

Lemma pixel_raw_1_2 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r628 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top (Y+1)(X+j)B 2)order_B
 (bits32(get F(Weights+4*(112*B+2)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r14 sem_r208 sem_r210 sem_r212 sem_r238 sem_r240 sem_r242 sem_r262 sem_r266 sem_r270 sem_r298 sem_r314 sem_r330 sem_r336 sem_r338 sem_r340 sem_r352 sem_r368 sem_r384 sem_r390 sem_r392 sem_r394 sem_r406 sem_r422 sem_r430 sem_r434 sem_r438 sem_r450 sem_r468 sem_r476 sem_r484 sem_r488 sem_r490 sem_r492 sem_r498 sem_r506 sem_r514 sem_r518 sem_r520 sem_r522 sem_r528 sem_r536 sem_r542 sem_r546 sem_r550 sem_r556 sem_r564 sem_r572 sem_r580 sem_r588 sem_r596 sem_r604 sem_r612 sem_r620 sem_r628].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(2*(Y+1)-Top+0)with(2*Y-Top+2)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+2))with(Weights+448*B+4*6)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+2))with(Weights+448*B+4*18)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+2))with(Weights+448*B+4*30)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+2))with(Weights+448*B+4*42)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+2))with(Weights+448*B+4*54)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+2))with(Weights+448*B+4*66)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+2))with(Weights+448*B+4*78)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+2))with(Weights+448*B+4*90)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+2))with(Weights+448*B+4*102)by ring.
replace(2*(Y+1)-Top+1)with(2*Y-Top+3)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+2))with(Weights+448*B+4*10)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+2))with(Weights+448*B+4*22)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+2))with(Weights+448*B+4*34)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+2))with(Weights+448*B+4*46)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+2))with(Weights+448*B+4*58)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+2))with(Weights+448*B+4*70)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+2))with(Weights+448*B+4*82)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+2))with(Weights+448*B+4*94)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+2))with(Weights+448*B+4*106)by ring.
replace(2*(Y+1)-Top+2)with(2*Y-Top+4)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+2))with(Weights+448*B+4*14)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+2))with(Weights+448*B+4*26)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+2))with(Weights+448*B+4*38)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+2))with(Weights+448*B+4*50)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+2))with(Weights+448*B+4*62)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+2))with(Weights+448*B+4*74)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+2))with(Weights+448*B+4*86)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+2))with(Weights+448*B+4*98)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+2))with(Weights+448*B+4*110)by ring.
replace(Weights+4*(112*B+2))with(Weights+448*B+4*2)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_1_2.

Lemma pixel_raw_1_3 : forall(F:ROMap)(Input Zero Weights H N Top Y B X j:Z),
 sem_r630 F Input Zero Weights H N Top Y B X j=
 fold_left(step_B F Input Zero Weights H N Top (Y+1)(X+j)B 3)order_B
 (bits32(get F(Weights+4*(112*B+3)))).
Proof.
 intros.
 change order_B with [(0,0,0);(0,1,0);(0,2,0);(1,0,0);(1,1,0);(1,2,0);(2,0,0);(2,1,0);(2,2,0);(0,0,1);(0,1,1);(0,2,1);(1,0,1);(1,1,1);(1,2,1);(2,0,1);(2,1,1);(2,2,1);(0,0,2);(0,1,2);(0,2,2);(1,0,2);(1,1,2);(1,2,2);(2,0,2);(2,1,2);(2,2,2)].
 cbv beta iota zeta delta[sem_r16 sem_r208 sem_r210 sem_r212 sem_r238 sem_r240 sem_r242 sem_r262 sem_r266 sem_r270 sem_r302 sem_r318 sem_r334 sem_r336 sem_r338 sem_r340 sem_r356 sem_r372 sem_r388 sem_r390 sem_r392 sem_r394 sem_r410 sem_r426 sem_r430 sem_r434 sem_r438 sem_r454 sem_r470 sem_r478 sem_r486 sem_r488 sem_r490 sem_r492 sem_r500 sem_r508 sem_r516 sem_r518 sem_r520 sem_r522 sem_r530 sem_r538 sem_r542 sem_r546 sem_r550 sem_r558 sem_r566 sem_r574 sem_r582 sem_r590 sem_r598 sem_r606 sem_r614 sem_r622 sem_r630].
 cbn[order_B List.flat_map List.map List.seq List.fold_left List.app Z.of_nat Pos.of_succ_nat].
 unfold step_B,weight_bits,masked_column,input_column.
 cbv beta iota zeta.
 replace(2*(Y+1)-Top+0)with(2*Y-Top+2)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+0)*4+3))with(Weights+448*B+4*7)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+0)*4+3))with(Weights+448*B+4*19)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+0)*4+3))with(Weights+448*B+4*31)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+0)*4+3))with(Weights+448*B+4*43)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+0)*4+3))with(Weights+448*B+4*55)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+0)*4+3))with(Weights+448*B+4*67)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+0)*4+3))with(Weights+448*B+4*79)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+0)*4+3))with(Weights+448*B+4*91)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+0)*4+3))with(Weights+448*B+4*103)by ring.
replace(2*(Y+1)-Top+1)with(2*Y-Top+3)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+1)*4+3))with(Weights+448*B+4*11)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+1)*4+3))with(Weights+448*B+4*23)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+1)*4+3))with(Weights+448*B+4*35)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+1)*4+3))with(Weights+448*B+4*47)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+1)*4+3))with(Weights+448*B+4*59)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+1)*4+3))with(Weights+448*B+4*71)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+1)*4+3))with(Weights+448*B+4*83)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+1)*4+3))with(Weights+448*B+4*95)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+1)*4+3))with(Weights+448*B+4*107)by ring.
replace(2*(Y+1)-Top+2)with(2*Y-Top+4)by ring.
replace(Weights+4*(112*B+4+(0*9+0*3+2)*4+3))with(Weights+448*B+4*15)by ring.
replace(Weights+4*(112*B+4+(0*9+1*3+2)*4+3))with(Weights+448*B+4*27)by ring.
replace(Weights+4*(112*B+4+(0*9+2*3+2)*4+3))with(Weights+448*B+4*39)by ring.
replace(Weights+4*(112*B+4+(1*9+0*3+2)*4+3))with(Weights+448*B+4*51)by ring.
replace(Weights+4*(112*B+4+(1*9+1*3+2)*4+3))with(Weights+448*B+4*63)by ring.
replace(Weights+4*(112*B+4+(1*9+2*3+2)*4+3))with(Weights+448*B+4*75)by ring.
replace(Weights+4*(112*B+4+(2*9+0*3+2)*4+3))with(Weights+448*B+4*87)by ring.
replace(Weights+4*(112*B+4+(2*9+1*3+2)*4+3))with(Weights+448*B+4*99)by ring.
replace(Weights+4*(112*B+4+(2*9+2*3+2)*4+3))with(Weights+448*B+4*111)by ring.
replace(Weights+4*(112*B+3))with(Weights+448*B+4*3)by ring.
 reflexivity.
Qed.
Print Assumptions pixel_raw_1_3.
