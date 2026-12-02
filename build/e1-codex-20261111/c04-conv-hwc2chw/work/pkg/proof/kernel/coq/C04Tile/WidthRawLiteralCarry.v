(* Public pixel correspondence for a full width tile. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeWidth.
From C04Actual Require Import WidthReadFacts PixelRaw RegisterObservation RegisterObservationFacts.
From C04Next Require Import WidthHistoryObservation.
Local Open Scope Z_scope.
Local Opaque nl_fma.
Ltac leaf_equal := lazymatch goal with
 | |- nl_fma _ _ _ = nl_fma _ _ _ => apply (f_equal3 nl_fma);leaf_equal
 | |- bits32 (get ?F ?a)=bits32 (get ?F ?b) => apply (f_equal (fun p:Z=>bits32 (get F p)));first [ring|lia]
 | |- bits32 (get ?F ?a)=bits_of_fp32 (get ?F ?b) => change (bits32 (get F a)=bits32 (get F b));apply (f_equal (fun p:Z=>bits32 (get F p)));first [ring|lia]
 | |- ?a = ?b => first [reflexivity | solve [ring] | solve [lia] | idtac "LEAF" a b;fail 1]
 end.
Lemma width_history_raw : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146:list Z),
0<=K -> K+4<=N -> Z.rem K 4=0 -> 0<=B -> 4*B<Cn ->
merge_width_108 F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 ->
reg_observes r147 (fun j=>raw_A F Input Zero Weights H N Top (Y) (K/2) B j) /\
reg_observes r148 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2) B j) /\
reg_observes r149 (fun j=>raw_A F Input Zero Weights H N Top (Y) (K/2+1) B j) /\
reg_observes r150 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2+1) B j).
Proof.
intros F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 HK HN HM HB HC HH.
pose proof (width_history_observe F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 HH) as (r0 & HL0 & HO147 & HO148 & HO149 & HO150).
pose proof (width_history_loads F Input Zero Weights H N Top Cn Y B K r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 HH) as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HL11 & HL16 & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HL31 & HL36 & HL41 & HL46 & HL51 & HL56 & HL61 & HL66 & HL71 & HL76 & HL81 & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HL96 & HL101 & HL106 & HL111 & HL116 & HL121 & HL126 & HL131 & HL136 & HL141 & HL146).
assert (LR0:forall j,0<=j<4 -> lane j r0=bits32 (get F (Weights+4*(112*B+0+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR1:forall j,0<=j<4 -> lane j r1=bits32 (get F (Weights+4*(112*B+4+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR2:forall j,0<=j<4 -> lane j r2=bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*K+0+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR3:forall j,0<=j<4 -> lane j r3=bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*K+0+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR4:forall j,0<=j<4 -> lane j r4=bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*K+0+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR5:forall j,0<=j<4 -> lane j r5=bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*K+0+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR6:forall j,0<=j<4 -> lane j r6=bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*K+0+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR11:forall j,0<=j<4 -> lane j r11=bits32 (get F (Weights+4*(112*B+8+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR16:forall j,0<=j<4 -> lane j r16=bits32 (get F (Weights+4*(112*B+12+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR21:forall j,0<=j<4 -> lane j r21=bits32 (get F (Weights+4*(112*B+16+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR22:forall j,0<=j<4 -> lane j r22=bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*K+4+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR23:forall j,0<=j<4 -> lane j r23=bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*K+4+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR24:forall j,0<=j<4 -> lane j r24=bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*K+4+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR25:forall j,0<=j<4 -> lane j r25=bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*K+4+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR26:forall j,0<=j<4 -> lane j r26=bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*K+4+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR31:forall j,0<=j<4 -> lane j r31=bits32 (get F (Weights+4*(112*B+20+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR36:forall j,0<=j<4 -> lane j r36=bits32 (get F (Weights+4*(112*B+24+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR41:forall j,0<=j<4 -> lane j r41=bits32 (get F (Weights+4*(112*B+28+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR46:forall j,0<=j<4 -> lane j r46=bits32 (get F (Weights+4*(112*B+32+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR51:forall j,0<=j<4 -> lane j r51=bits32 (get F (Weights+4*(112*B+36+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR56:forall j,0<=j<4 -> lane j r56=bits32 (get F (Weights+4*(112*B+40+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR61:forall j,0<=j<4 -> lane j r61=bits32 (get F (Weights+4*(112*B+44+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR66:forall j,0<=j<4 -> lane j r66=bits32 (get F (Weights+4*(112*B+48+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR71:forall j,0<=j<4 -> lane j r71=bits32 (get F (Weights+4*(112*B+52+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR76:forall j,0<=j<4 -> lane j r76=bits32 (get F (Weights+4*(112*B+56+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR81:forall j,0<=j<4 -> lane j r81=bits32 (get F (Weights+4*(112*B+60+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR86:forall j,0<=j<4 -> lane j r86=bits32 (get F (Weights+4*(112*B+64+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR87:forall j,0<=j<4 -> lane j r87=bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*K+8+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR88:forall j,0<=j<4 -> lane j r88=bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*K+8+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR89:forall j,0<=j<4 -> lane j r89=bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*K+8+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR90:forall j,0<=j<4 -> lane j r90=bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*K+8+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR91:forall j,0<=j<4 -> lane j r91=bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*K+8+j)))) by (intros j Hj;eapply width_image_read;eassumption||lia).
assert (LR96:forall j,0<=j<4 -> lane j r96=bits32 (get F (Weights+4*(112*B+68+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR101:forall j,0<=j<4 -> lane j r101=bits32 (get F (Weights+4*(112*B+72+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR106:forall j,0<=j<4 -> lane j r106=bits32 (get F (Weights+4*(112*B+76+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR111:forall j,0<=j<4 -> lane j r111=bits32 (get F (Weights+4*(112*B+80+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR116:forall j,0<=j<4 -> lane j r116=bits32 (get F (Weights+4*(112*B+84+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR121:forall j,0<=j<4 -> lane j r121=bits32 (get F (Weights+4*(112*B+88+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR126:forall j,0<=j<4 -> lane j r126=bits32 (get F (Weights+4*(112*B+92+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR131:forall j,0<=j<4 -> lane j r131=bits32 (get F (Weights+4*(112*B+96+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR136:forall j,0<=j<4 -> lane j r136=bits32 (get F (Weights+4*(112*B+100+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR141:forall j,0<=j<4 -> lane j r141=bits32 (get F (Weights+4*(112*B+104+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR146:forall j,0<=j<4 -> lane j r146=bits32 (get F (Weights+4*(112*B+108+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (HE:2*(K/2)=K) by (apply width_even;assumption).
split; [|split; [|split]].
- eapply reg_observes_ext; [exact HO147|].
 intros j Hj;rewrite fullwindow_raw by lia.
 cbv beta iota zeta delta [order_A flat_map map seq app fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
 unfold weight_bits,image_bits.
 repeat rewrite LR0 by lia.
 repeat rewrite LR1 by lia.
 repeat rewrite LR2 by lia.
 repeat rewrite LR3 by lia.
 repeat rewrite LR4 by lia.
 repeat rewrite LR5 by lia.
 repeat rewrite LR6 by lia.
 repeat rewrite LR11 by lia.
 repeat rewrite LR16 by lia.
 repeat rewrite LR21 by lia.
 repeat rewrite LR22 by lia.
 repeat rewrite LR23 by lia.
 repeat rewrite LR24 by lia.
 repeat rewrite LR25 by lia.
 repeat rewrite LR26 by lia.
 repeat rewrite LR31 by lia.
 repeat rewrite LR36 by lia.
 repeat rewrite LR41 by lia.
 repeat rewrite LR46 by lia.
 repeat rewrite LR51 by lia.
 repeat rewrite LR56 by lia.
 repeat rewrite LR61 by lia.
 repeat rewrite LR66 by lia.
 repeat rewrite LR71 by lia.
 repeat rewrite LR76 by lia.
 repeat rewrite LR81 by lia.
 repeat rewrite LR86 by lia.
 repeat rewrite LR87 by lia.
 repeat rewrite LR88 by lia.
 repeat rewrite LR89 by lia.
 repeat rewrite LR90 by lia.
 repeat rewrite LR91 by lia.
 repeat rewrite LR96 by lia.
 repeat rewrite LR101 by lia.
 repeat rewrite LR106 by lia.
 repeat rewrite LR111 by lia.
 repeat rewrite LR116 by lia.
 repeat rewrite LR121 by lia.
 repeat rewrite LR126 by lia.
 repeat rewrite LR131 by lia.
 repeat rewrite LR136 by lia.
 repeat rewrite LR141 by lia.
 repeat rewrite LR146 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
 replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
 replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
 replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
 destruct (Z.eqb_spec K 0) as [HZ|HZ]; [subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
 all: repeat match goal with |- context[Z.ltb ?c 0] => let E:=fresh in first [assert (E:Z.ltb c 0=true) by (apply Z.ltb_lt;lia)|assert (E:Z.ltb c 0=false) by (apply Z.ltb_ge;lia)];rewrite E end.
 all: leaf_equal.
- eapply reg_observes_ext; [exact HO148|].
 intros j Hj;rewrite fullwindow_raw by lia.
 cbv beta iota zeta delta [order_A flat_map map seq app fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
 unfold weight_bits,image_bits.
 repeat rewrite LR0 by lia.
 repeat rewrite LR1 by lia.
 repeat rewrite LR2 by lia.
 repeat rewrite LR3 by lia.
 repeat rewrite LR4 by lia.
 repeat rewrite LR5 by lia.
 repeat rewrite LR6 by lia.
 repeat rewrite LR11 by lia.
 repeat rewrite LR16 by lia.
 repeat rewrite LR21 by lia.
 repeat rewrite LR22 by lia.
 repeat rewrite LR23 by lia.
 repeat rewrite LR24 by lia.
 repeat rewrite LR25 by lia.
 repeat rewrite LR26 by lia.
 repeat rewrite LR31 by lia.
 repeat rewrite LR36 by lia.
 repeat rewrite LR41 by lia.
 repeat rewrite LR46 by lia.
 repeat rewrite LR51 by lia.
 repeat rewrite LR56 by lia.
 repeat rewrite LR61 by lia.
 repeat rewrite LR66 by lia.
 repeat rewrite LR71 by lia.
 repeat rewrite LR76 by lia.
 repeat rewrite LR81 by lia.
 repeat rewrite LR86 by lia.
 repeat rewrite LR87 by lia.
 repeat rewrite LR88 by lia.
 repeat rewrite LR89 by lia.
 repeat rewrite LR90 by lia.
 repeat rewrite LR91 by lia.
 repeat rewrite LR96 by lia.
 repeat rewrite LR101 by lia.
 repeat rewrite LR106 by lia.
 repeat rewrite LR111 by lia.
 repeat rewrite LR116 by lia.
 repeat rewrite LR121 by lia.
 repeat rewrite LR126 by lia.
 repeat rewrite LR131 by lia.
 repeat rewrite LR136 by lia.
 repeat rewrite LR141 by lia.
 repeat rewrite LR146 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
 replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
 replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
 replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
 destruct (Z.eqb_spec K 0) as [HZ|HZ]; [subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
 all: repeat match goal with |- context[Z.ltb ?c 0] => let E:=fresh in first [assert (E:Z.ltb c 0=true) by (apply Z.ltb_lt;lia)|assert (E:Z.ltb c 0=false) by (apply Z.ltb_ge;lia)];rewrite E end.
 all: leaf_equal.
- eapply reg_observes_ext; [exact HO149|].
 intros j Hj;rewrite fullwindow_raw by lia.
 cbv beta iota zeta delta [order_A flat_map map seq app fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
 unfold weight_bits,image_bits.
 repeat rewrite LR0 by lia.
 repeat rewrite LR1 by lia.
 repeat rewrite LR2 by lia.
 repeat rewrite LR3 by lia.
 repeat rewrite LR4 by lia.
 repeat rewrite LR5 by lia.
 repeat rewrite LR6 by lia.
 repeat rewrite LR11 by lia.
 repeat rewrite LR16 by lia.
 repeat rewrite LR21 by lia.
 repeat rewrite LR22 by lia.
 repeat rewrite LR23 by lia.
 repeat rewrite LR24 by lia.
 repeat rewrite LR25 by lia.
 repeat rewrite LR26 by lia.
 repeat rewrite LR31 by lia.
 repeat rewrite LR36 by lia.
 repeat rewrite LR41 by lia.
 repeat rewrite LR46 by lia.
 repeat rewrite LR51 by lia.
 repeat rewrite LR56 by lia.
 repeat rewrite LR61 by lia.
 repeat rewrite LR66 by lia.
 repeat rewrite LR71 by lia.
 repeat rewrite LR76 by lia.
 repeat rewrite LR81 by lia.
 repeat rewrite LR86 by lia.
 repeat rewrite LR87 by lia.
 repeat rewrite LR88 by lia.
 repeat rewrite LR89 by lia.
 repeat rewrite LR90 by lia.
 repeat rewrite LR91 by lia.
 repeat rewrite LR96 by lia.
 repeat rewrite LR101 by lia.
 repeat rewrite LR106 by lia.
 repeat rewrite LR111 by lia.
 repeat rewrite LR116 by lia.
 repeat rewrite LR121 by lia.
 repeat rewrite LR126 by lia.
 repeat rewrite LR131 by lia.
 repeat rewrite LR136 by lia.
 repeat rewrite LR141 by lia.
 repeat rewrite LR146 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
 replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
 replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
 replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
 destruct (Z.eqb_spec K 0) as [HZ|HZ]; [subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
 all: repeat match goal with |- context[Z.ltb ?c 0] => let E:=fresh in first [assert (E:Z.ltb c 0=true) by (apply Z.ltb_lt;lia)|assert (E:Z.ltb c 0=false) by (apply Z.ltb_ge;lia)];rewrite E end.
 all: leaf_equal.
- eapply reg_observes_ext; [exact HO150|].
 intros j Hj;rewrite fullwindow_raw by lia.
 cbv beta iota zeta delta [order_A flat_map map seq app fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
 unfold weight_bits,image_bits.
 repeat rewrite LR0 by lia.
 repeat rewrite LR1 by lia.
 repeat rewrite LR2 by lia.
 repeat rewrite LR3 by lia.
 repeat rewrite LR4 by lia.
 repeat rewrite LR5 by lia.
 repeat rewrite LR6 by lia.
 repeat rewrite LR11 by lia.
 repeat rewrite LR16 by lia.
 repeat rewrite LR21 by lia.
 repeat rewrite LR22 by lia.
 repeat rewrite LR23 by lia.
 repeat rewrite LR24 by lia.
 repeat rewrite LR25 by lia.
 repeat rewrite LR26 by lia.
 repeat rewrite LR31 by lia.
 repeat rewrite LR36 by lia.
 repeat rewrite LR41 by lia.
 repeat rewrite LR46 by lia.
 repeat rewrite LR51 by lia.
 repeat rewrite LR56 by lia.
 repeat rewrite LR61 by lia.
 repeat rewrite LR66 by lia.
 repeat rewrite LR71 by lia.
 repeat rewrite LR76 by lia.
 repeat rewrite LR81 by lia.
 repeat rewrite LR86 by lia.
 repeat rewrite LR87 by lia.
 repeat rewrite LR88 by lia.
 repeat rewrite LR89 by lia.
 repeat rewrite LR90 by lia.
 repeat rewrite LR91 by lia.
 repeat rewrite LR96 by lia.
 repeat rewrite LR101 by lia.
 repeat rewrite LR106 by lia.
 repeat rewrite LR111 by lia.
 repeat rewrite LR116 by lia.
 repeat rewrite LR121 by lia.
 repeat rewrite LR126 by lia.
 repeat rewrite LR131 by lia.
 repeat rewrite LR136 by lia.
 repeat rewrite LR141 by lia.
 repeat rewrite LR146 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+0)+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+1)+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+2)+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+3)+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change (lane 1 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change (lane 2 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change (lane 3 (width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32 (get F (row_base Input Zero H N (2*Y-Top+4)+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
 replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
 replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
 replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
 destruct (Z.eqb_spec K 0) as [HZ|HZ]; [subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
 all: repeat match goal with |- context[Z.ltb ?c 0] => let E:=fresh in first [assert (E:Z.ltb c 0=true) by (apply Z.ltb_lt;lia)|assert (E:Z.ltb c 0=false) by (apply Z.ltb_ge;lia)];rewrite E end.
 all: leaf_equal.
Qed.
Print Assumptions width_history_raw.
