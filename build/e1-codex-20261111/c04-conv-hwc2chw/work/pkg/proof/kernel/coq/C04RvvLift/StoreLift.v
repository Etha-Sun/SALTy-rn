(* Composition of pinned RVV clamp functions after the exact original FMA history. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Rvv Require Import ActiveFacts BModel StoreFacts.
From C04Tile Require Import GenericTileModel.
From C04RvvSmall Require Import MergeB.
From C04RvvLift Require Import Lift PixelLift ClampLift.
Local Open Scope Z_scope.
Local Opaque rv_ffma rv_fmax rv_fmin.
Lemma stored_pixel_0_0 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r440(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 0 0.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_0_0 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_0_0.
Lemma stored_pixel_0_1 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r444(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 0 1.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_0_1 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_0_1.
Lemma stored_pixel_0_2 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r448(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 0 2.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_0_2 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_0_2.
Lemma stored_pixel_0_3 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r452(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 0 3.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_0_3 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_0_3.
Lemma stored_pixel_1_0 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r624(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 1 0.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_1_0 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_1_0.
Lemma stored_pixel_1_1 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r626(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 1 1.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_1_1 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_1_1.
Lemma stored_pixel_1_2 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r628(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 1 2.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_1_2 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_1_2.
Lemma stored_pixel_1_3 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 rv_vse_f32_list VL(rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r630(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)=
 hc_tile_values(b_raw F Input Zero Weights H N Top(bits32 Lo)(bits32 Hi))(4*B)Y X VL 1 3.
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 apply active_store_tile;[lia|].
 replace((4*B)/4)with B by(replace(4*B)with(B*4)by ring;rewrite Z.div_mul by lia;reflexivity).
 try(replace(Y+0)with Y by ring).
 exact(clamped_pixel_1_3 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST).
Qed.
Print Assumptions stored_pixel_1_3.
