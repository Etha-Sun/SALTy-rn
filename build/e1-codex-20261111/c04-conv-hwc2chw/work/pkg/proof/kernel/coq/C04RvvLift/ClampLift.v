(* Composition of pinned RVV clamp functions after the exact original FMA history. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Rvv Require Import ActiveFacts.
From C04RvvSmall Require Import MergeB.
From C04RvvLift Require Import Lift PixelLift.
Local Open Scope Z_scope.
Local Opaque rv_ffma rv_fmax rv_fmin.
Lemma clamped_pixel_0_0 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r440(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top Y(X+j)B 0(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r440(sem_r440 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r440(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_0_0;reflexivity.
Qed.
Print Assumptions clamped_pixel_0_0.
Lemma clamped_pixel_0_1 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r444(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top Y(X+j)B 1(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r444(sem_r444 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r444(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_0_1;reflexivity.
Qed.
Print Assumptions clamped_pixel_0_1.
Lemma clamped_pixel_0_2 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r448(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top Y(X+j)B 2(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r448(sem_r448 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r448(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_0_2;reflexivity.
Qed.
Print Assumptions clamped_pixel_0_2.
Lemma clamped_pixel_0_3 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r452(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top Y(X+j)B 3(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r452(sem_r452 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r452(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_0_3;reflexivity.
Qed.
Print Assumptions clamped_pixel_0_3.
Lemma clamped_pixel_1_0 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r624(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top (Y+1)(X+j)B 0(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r624(sem_r624 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r624(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_1_0;reflexivity.
Qed.
Print Assumptions clamped_pixel_1_0.
Lemma clamped_pixel_1_1 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r626(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top (Y+1)(X+j)B 1(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r626(sem_r626 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r626(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_1_1;reflexivity.
Qed.
Print Assumptions clamped_pixel_1_1.
Lemma clamped_pixel_1_2 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r628(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top (Y+1)(X+j)B 2(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r628(sem_r628 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r628(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_1_2;reflexivity.
Qed.
Print Assumptions clamped_pixel_1_2.
Lemma clamped_pixel_1_3 : forall(F:ROMap)(Input Zero Weights H N Top Y B X VL Vmax:Z)(IX:list Z)(r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548:list Z)(Lo Hi:fp32)(Tmax Tmin:list Z),
 1<=VL<=Vmax ->0<=N ->0<=X ->6*(X+VL)<=3*N+6 ->
 active_eq VL IX(fun j=>u32(2*(X+j)-1)) ->
 b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 ->
 active_eq VL (rv_vfmin_vf_list VL (rv_vfmax_vf_list VL r630(bits32 Lo)++Tmax)(bits32 Hi)++Tmin)
 (fun j=>pixel_B F Input Zero Weights H N Top (Y+1)(X+j)B 3(bits32 Lo)(bits32 Hi)).
Proof.
 intros F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 Lo Hi Tmax Tmin HV HN HX HB HI HIST.
 pose proof(lift_b_merge_216 F Input Zero Weights H N Top Y B X VL Vmax IX r0 r440 r444 r448 r452 r624 r626 r628 r630 r22 r18 r20 r24 r30 r26 r28 r32 r38 r34 r36 r48 r50 r52 r54 r56 r58 r62 r66 r70 r104 r106 r108 r134 r136 r138 r158 r162 r166 r208 r210 r212 r238 r240 r242 r262 r266 r270 r336 r338 r340 r390 r392 r394 r430 r434 r438 r488 r490 r492 r518 r520 r522 r542 r546 r550 r456 r458 r459 r460 r461 r462 r463 r60 r64 r68 r156 r160 r164 r260 r264 r268 r428 r432 r436 r540 r544 r548 HV HN HX HB HI HIST)as HA.
 assert(HR:active_eq VL r630(sem_r630 F Input Zero Weights H N Top Y B X))by tauto.
 intros k HK.
 rewrite(active_min VL _ (bits32 Hi) Tmin _ (active_max VL r630(bits32 Lo)Tmax _ HR) k HK).
 unfold pixel_B;rewrite pixel_raw_1_3;reflexivity.
Qed.
Print Assumptions clamped_pixel_1_3.
