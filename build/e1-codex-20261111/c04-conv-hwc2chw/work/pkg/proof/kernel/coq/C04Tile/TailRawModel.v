(* Relate every stored final-window accumulator to the public A fold. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeTail.
From C04Actual Require Import PixelRaw WidthReadFacts ArithmeticTactics RegisterObservation RegisterObservationFacts.
From C04Tile Require Import TailHistoryObservation TailHistoryLeaves TailReadFacts RawFilterProof.
Local Open Scope Z_scope.
Local Opaque nl_fma.
Ltac leaf_equal := lazymatch goal with
 | |- nl_fma _ _ _ = nl_fma _ _ _ =>apply (f_equal3 nl_fma);leaf_equal
 | |- bits32(get ?F ?a)=bits32(get ?F ?b) =>apply(f_equal(fun p:Z=>bits32(get F p)));first[ring|lia]
 | |- bits32(get ?F ?a)=bits_of_fp32(get ?F ?b) =>change(bits32(get F a)=bits32(get F b));apply(f_equal(fun p:Z=>bits32(get F p)));first[ring|lia]
 | |- ?a = ?b =>first[reflexivity|solve[ring]|solve[lia]|idtac "LEAF" a b;fail 1]
 end.
Lemma tail_history_raw_1 : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
0<=K -> Z.rem K 4=0 -> N-K=1 ->0<=B ->4*B<Cn ->merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
reg_observes t131 (fun j=>raw_A F Input Zero Weights H N Top (Y) (K/2) B j) /\
reg_observes t132 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2) B j).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HK HM Hrem HB HC HH.
pose proof (tail_history_observe_1 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 Hrem HH) as (t0 & HL0 & HO131 & HO132 & HO104 & HO105).
pose proof (tail_history_leaves F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HH) as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HL11 & HL16 & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HL31 & HL36 & HL41 & HL46 & HL51 & HL56 & HL61 & HL66 & HL71 & HL76 & HL81 & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HL96 & HL101).
assert (HG:(2<?N-K)=false) by (apply Z.ltb_ge;lia).
assert (HEb:(2<=?N-K)=false) by (apply Z.leb_gt;lia).
rewrite ?HG,?HEb in HL22.
rewrite ?HG,?HEb in HL23.
rewrite ?HG,?HEb in HL24.
rewrite ?HG,?HEb in HL25.
rewrite ?HG,?HEb in HL26.
rewrite ?HG,?HEb in HL87.
rewrite ?HG,?HEb in HL88.
rewrite ?HG,?HEb in HL89.
rewrite ?HG,?HEb in HL90.
rewrite ?HG,?HEb in HL91.
assert (LR0:forall j,0<=j<4 ->lane j t0=bits32(get F (Weights+4*(112*B+0+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR1:forall j,0<=j<4 ->lane j t1=bits32(get F (Weights+4*(112*B+4+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR2:forall j,0<=j<4 ->lane j t2=bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 t2 j);eassumption||lia).
assert (LR3:forall j,0<=j<4 ->lane j t3=bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 t3 j);eassumption||lia).
assert (LR4:forall j,0<=j<4 ->lane j t4=bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 t4 j);eassumption||lia).
assert (LR5:forall j,0<=j<4 ->lane j t5=bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 t5 j);eassumption||lia).
assert (LR6:forall j,0<=j<4 ->lane j t6=bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 t6 j);eassumption||lia).
assert (LR11:forall j,0<=j<4 ->lane j t11=bits32(get F (Weights+4*(112*B+8+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR16:forall j,0<=j<4 ->lane j t16=bits32(get F (Weights+4*(112*B+12+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR21:forall j,0<=j<4 ->lane j t21=bits32(get F (Weights+4*(112*B+16+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR22:forall j,0<=j<4 ->lane j t22=0) by (intros j Hj;rewrite HL22;apply zero_move_lane;assumption).
assert (LR23:forall j,0<=j<4 ->lane j t23=0) by (intros j Hj;rewrite HL23;apply zero_move_lane;assumption).
assert (LR24:forall j,0<=j<4 ->lane j t24=0) by (intros j Hj;rewrite HL24;apply zero_move_lane;assumption).
assert (LR25:forall j,0<=j<4 ->lane j t25=0) by (intros j Hj;rewrite HL25;apply zero_move_lane;assumption).
assert (LR26:forall j,0<=j<4 ->lane j t26=0) by (intros j Hj;rewrite HL26;apply zero_move_lane;assumption).
assert (LR31:forall j,0<=j<4 ->lane j t31=bits32(get F (Weights+4*(112*B+20+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR36:forall j,0<=j<4 ->lane j t36=bits32(get F (Weights+4*(112*B+24+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR41:forall j,0<=j<4 ->lane j t41=bits32(get F (Weights+4*(112*B+28+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR46:forall j,0<=j<4 ->lane j t46=bits32(get F (Weights+4*(112*B+32+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR51:forall j,0<=j<4 ->lane j t51=bits32(get F (Weights+4*(112*B+36+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR56:forall j,0<=j<4 ->lane j t56=bits32(get F (Weights+4*(112*B+40+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR61:forall j,0<=j<4 ->lane j t61=bits32(get F (Weights+4*(112*B+44+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR66:forall j,0<=j<4 ->lane j t66=bits32(get F (Weights+4*(112*B+48+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR71:forall j,0<=j<4 ->lane j t71=bits32(get F (Weights+4*(112*B+52+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR76:forall j,0<=j<4 ->lane j t76=bits32(get F (Weights+4*(112*B+56+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR81:forall j,0<=j<4 ->lane j t81=bits32(get F (Weights+4*(112*B+60+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR86:forall j,0<=j<4 ->lane j t86=bits32(get F (Weights+4*(112*B+64+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR87:lane 0 t87=0) by (rewrite HL87;apply zero_move_lane;lia).
assert (LR88:lane 0 t88=0) by (rewrite HL88;apply zero_move_lane;lia).
assert (LR89:lane 0 t89=0) by (rewrite HL89;apply zero_move_lane;lia).
assert (LR90:lane 0 t90=0) by (rewrite HL90;apply zero_move_lane;lia).
assert (LR91:lane 0 t91=0) by (rewrite HL91;apply zero_move_lane;lia).
assert (LR96:forall j,0<=j<4 ->lane j t96=bits32(get F (Weights+4*(112*B+68+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR101:forall j,0<=j<4 ->lane j t101=bits32(get F (Weights+4*(112*B+72+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (HE:2*(K/2)=K) by (apply width_even;assumption).
split.
- eapply reg_observes_ext;[exact HO131|];intros j Hj;rewrite lastwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
- eapply reg_observes_ext;[exact HO132|];intros j Hj;rewrite lastwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
Qed.
Print Assumptions tail_history_raw_1.
Lemma tail_history_raw_2 : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
0<=K -> Z.rem K 4=0 -> N-K=2 ->0<=B ->4*B<Cn ->merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
reg_observes t131 (fun j=>raw_A F Input Zero Weights H N Top (Y) (K/2) B j) /\
reg_observes t132 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2) B j).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HK HM Hrem HB HC HH.
pose proof (tail_history_observe_2 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 Hrem HH) as (t0 & t106 & t109 & t112 & t115 & t118 & t121 & t124 & t127 & t130 & HL0 & HL106 & HL109 & HL112 & HL115 & HL118 & HL121 & HL124 & HL127 & HL130 & HO131 & HO132 & HO104 & HO105).
pose proof (tail_history_leaves F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HH) as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HL11 & HL16 & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HL31 & HL36 & HL41 & HL46 & HL51 & HL56 & HL61 & HL66 & HL71 & HL76 & HL81 & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HL96 & HL101).
assert (HG:(2<?N-K)=false) by (apply Z.ltb_ge;lia).
assert (HEb:(2<=?N-K)=true) by (apply Z.leb_le;lia).
rewrite ?HG,?HEb in HL22.
rewrite ?HG,?HEb in HL23.
rewrite ?HG,?HEb in HL24.
rewrite ?HG,?HEb in HL25.
rewrite ?HG,?HEb in HL26.
rewrite ?HG,?HEb in HL87.
rewrite ?HG,?HEb in HL88.
rewrite ?HG,?HEb in HL89.
rewrite ?HG,?HEb in HL90.
rewrite ?HG,?HEb in HL91.
assert (LR0:forall j,0<=j<4 ->lane j t0=bits32(get F (Weights+4*(112*B+0+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR1:forall j,0<=j<4 ->lane j t1=bits32(get F (Weights+4*(112*B+4+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR2:forall j,0<=j<4 ->lane j t2=bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 t2 j);eassumption||lia).
assert (LR3:forall j,0<=j<4 ->lane j t3=bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 t3 j);eassumption||lia).
assert (LR4:forall j,0<=j<4 ->lane j t4=bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 t4 j);eassumption||lia).
assert (LR5:forall j,0<=j<4 ->lane j t5=bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 t5 j);eassumption||lia).
assert (LR6:forall j,0<=j<4 ->lane j t6=bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 t6 j);eassumption||lia).
assert (LR11:forall j,0<=j<4 ->lane j t11=bits32(get F (Weights+4*(112*B+8+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR16:forall j,0<=j<4 ->lane j t16=bits32(get F (Weights+4*(112*B+12+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR21:forall j,0<=j<4 ->lane j t21=bits32(get F (Weights+4*(112*B+16+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR22:forall j,0<=j<4 ->lane j t22=bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+0)) N K 4 t22 j);eassumption||lia).
assert (LR23:forall j,0<=j<4 ->lane j t23=bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+1)) N K 4 t23 j);eassumption||lia).
assert (LR24:forall j,0<=j<4 ->lane j t24=bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+2)) N K 4 t24 j);eassumption||lia).
assert (LR25:forall j,0<=j<4 ->lane j t25=bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+3)) N K 4 t25 j);eassumption||lia).
assert (LR26:forall j,0<=j<4 ->lane j t26=bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+4)) N K 4 t26 j);eassumption||lia).
assert (LR31:forall j,0<=j<4 ->lane j t31=bits32(get F (Weights+4*(112*B+20+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR36:forall j,0<=j<4 ->lane j t36=bits32(get F (Weights+4*(112*B+24+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR41:forall j,0<=j<4 ->lane j t41=bits32(get F (Weights+4*(112*B+28+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR46:forall j,0<=j<4 ->lane j t46=bits32(get F (Weights+4*(112*B+32+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR51:forall j,0<=j<4 ->lane j t51=bits32(get F (Weights+4*(112*B+36+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR56:forall j,0<=j<4 ->lane j t56=bits32(get F (Weights+4*(112*B+40+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR61:forall j,0<=j<4 ->lane j t61=bits32(get F (Weights+4*(112*B+44+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR66:forall j,0<=j<4 ->lane j t66=bits32(get F (Weights+4*(112*B+48+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR71:forall j,0<=j<4 ->lane j t71=bits32(get F (Weights+4*(112*B+52+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR76:forall j,0<=j<4 ->lane j t76=bits32(get F (Weights+4*(112*B+56+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR81:forall j,0<=j<4 ->lane j t81=bits32(get F (Weights+4*(112*B+60+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR86:forall j,0<=j<4 ->lane j t86=bits32(get F (Weights+4*(112*B+64+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR87:lane 0 t87=0) by (rewrite HL87;apply zero_move_lane;lia).
assert (LR88:lane 0 t88=0) by (rewrite HL88;apply zero_move_lane;lia).
assert (LR89:lane 0 t89=0) by (rewrite HL89;apply zero_move_lane;lia).
assert (LR90:lane 0 t90=0) by (rewrite HL90;apply zero_move_lane;lia).
assert (LR91:lane 0 t91=0) by (rewrite HL91;apply zero_move_lane;lia).
assert (LR96:forall j,0<=j<4 ->lane j t96=bits32(get F (Weights+4*(112*B+68+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR101:forall j,0<=j<4 ->lane j t101=bits32(get F (Weights+4*(112*B+72+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR106:forall j,0<=j<4 ->lane j t106=bits32(get F (Weights+4*(112*B+76+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR109:forall j,0<=j<4 ->lane j t109=bits32(get F (Weights+4*(112*B+80+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR112:forall j,0<=j<4 ->lane j t112=bits32(get F (Weights+4*(112*B+84+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR115:forall j,0<=j<4 ->lane j t115=bits32(get F (Weights+4*(112*B+88+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR118:forall j,0<=j<4 ->lane j t118=bits32(get F (Weights+4*(112*B+92+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR121:forall j,0<=j<4 ->lane j t121=bits32(get F (Weights+4*(112*B+96+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR124:forall j,0<=j<4 ->lane j t124=bits32(get F (Weights+4*(112*B+100+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR127:forall j,0<=j<4 ->lane j t127=bits32(get F (Weights+4*(112*B+104+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR130:forall j,0<=j<4 ->lane j t130=bits32(get F (Weights+4*(112*B+108+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (HE:2*(K/2)=K) by (apply width_even;assumption).
split.
- eapply reg_observes_ext;[exact HO131|];intros j Hj;rewrite fullwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
repeat rewrite LR109 by lia.
repeat rewrite LR112 by lia.
repeat rewrite LR115 by lia.
repeat rewrite LR118 by lia.
repeat rewrite LR121 by lia.
repeat rewrite LR124 by lia.
repeat rewrite LR127 by lia.
repeat rewrite LR130 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
- eapply reg_observes_ext;[exact HO132|];intros j Hj;rewrite fullwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
repeat rewrite LR109 by lia.
repeat rewrite LR112 by lia.
repeat rewrite LR115 by lia.
repeat rewrite LR118 by lia.
repeat rewrite LR121 by lia.
repeat rewrite LR124 by lia.
repeat rewrite LR127 by lia.
repeat rewrite LR130 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
Qed.
Print Assumptions tail_history_raw_2.
Lemma tail_history_raw_3 : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
0<=K -> Z.rem K 4=0 -> N-K=3 ->0<=B ->4*B<Cn ->merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
reg_observes t131 (fun j=>raw_A F Input Zero Weights H N Top (Y) (K/2) B j) /\
reg_observes t132 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2) B j) /\
reg_observes t104 (fun j=>raw_A F Input Zero Weights H N Top (Y) (K/2+1) B j) /\
reg_observes t105 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2+1) B j).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HK HM Hrem HB HC HH.
pose proof (tail_history_observe_3 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 Hrem HH) as (t0 & t106 & t109 & t112 & t115 & t118 & t121 & t124 & t127 & t130 & HL0 & HL106 & HL109 & HL112 & HL115 & HL118 & HL121 & HL124 & HL127 & HL130 & HO131 & HO132 & HO104 & HO105).
pose proof (tail_history_leaves F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HH) as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6 & HL11 & HL16 & HL21 & HL22 & HL23 & HL24 & HL25 & HL26 & HL31 & HL36 & HL41 & HL46 & HL51 & HL56 & HL61 & HL66 & HL71 & HL76 & HL81 & HL86 & HL87 & HL88 & HL89 & HL90 & HL91 & HL96 & HL101).
assert (HG:(2<?N-K)=true) by (apply Z.ltb_lt;lia).
assert (HEb:(2<=?N-K)=true) by (apply Z.leb_le;lia).
rewrite ?HG,?HEb in HL22.
rewrite ?HG,?HEb in HL23.
rewrite ?HG,?HEb in HL24.
rewrite ?HG,?HEb in HL25.
rewrite ?HG,?HEb in HL26.
rewrite ?HG,?HEb in HL87.
rewrite ?HG,?HEb in HL88.
rewrite ?HG,?HEb in HL89.
rewrite ?HG,?HEb in HL90.
rewrite ?HG,?HEb in HL91.
assert (LR0:forall j,0<=j<4 ->lane j t0=bits32(get F (Weights+4*(112*B+0+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR1:forall j,0<=j<4 ->lane j t1=bits32(get F (Weights+4*(112*B+4+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR2:forall j,0<=j<4 ->lane j t2=bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 t2 j);eassumption||lia).
assert (LR3:forall j,0<=j<4 ->lane j t3=bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 t3 j);eassumption||lia).
assert (LR4:forall j,0<=j<4 ->lane j t4=bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 t4 j);eassumption||lia).
assert (LR5:forall j,0<=j<4 ->lane j t5=bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 t5 j);eassumption||lia).
assert (LR6:forall j,0<=j<4 ->lane j t6=bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*K+0+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 t6 j);eassumption||lia).
assert (LR11:forall j,0<=j<4 ->lane j t11=bits32(get F (Weights+4*(112*B+8+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR16:forall j,0<=j<4 ->lane j t16=bits32(get F (Weights+4*(112*B+12+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR21:forall j,0<=j<4 ->lane j t21=bits32(get F (Weights+4*(112*B+16+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR22:forall j,0<=j<4 ->lane j t22=bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+0)) N K 4 t22 j);eassumption||lia).
assert (LR23:forall j,0<=j<4 ->lane j t23=bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+1)) N K 4 t23 j);eassumption||lia).
assert (LR24:forall j,0<=j<4 ->lane j t24=bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+2)) N K 4 t24 j);eassumption||lia).
assert (LR25:forall j,0<=j<4 ->lane j t25=bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+3)) N K 4 t25 j);eassumption||lia).
assert (LR26:forall j,0<=j<4 ->lane j t26=bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*K+4+j)))) by (intros j Hj;apply (tail_image_read F (row_base Input Zero H N (2*Y-Top+4)) N K 4 t26 j);eassumption||lia).
assert (LR31:forall j,0<=j<4 ->lane j t31=bits32(get F (Weights+4*(112*B+20+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR36:forall j,0<=j<4 ->lane j t36=bits32(get F (Weights+4*(112*B+24+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR41:forall j,0<=j<4 ->lane j t41=bits32(get F (Weights+4*(112*B+28+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR46:forall j,0<=j<4 ->lane j t46=bits32(get F (Weights+4*(112*B+32+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR51:forall j,0<=j<4 ->lane j t51=bits32(get F (Weights+4*(112*B+36+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR56:forall j,0<=j<4 ->lane j t56=bits32(get F (Weights+4*(112*B+40+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR61:forall j,0<=j<4 ->lane j t61=bits32(get F (Weights+4*(112*B+44+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR66:forall j,0<=j<4 ->lane j t66=bits32(get F (Weights+4*(112*B+48+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR71:forall j,0<=j<4 ->lane j t71=bits32(get F (Weights+4*(112*B+52+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR76:forall j,0<=j<4 ->lane j t76=bits32(get F (Weights+4*(112*B+56+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR81:forall j,0<=j<4 ->lane j t81=bits32(get F (Weights+4*(112*B+60+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR86:forall j,0<=j<4 ->lane j t86=bits32(get F (Weights+4*(112*B+64+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR87:lane 0 t87=bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*K+8)))).
{ rewrite HL87;rewrite Z.quot_div_nonneg by lia;replace (((row_base Input Zero H N (2*Y-Top+0))+12*K-(row_base Input Zero H N (2*Y-Top+0)))/4+8) with (3*K+8) by scalar_arithmetic;apply tail_lane_read;lia. }
assert (LR88:lane 0 t88=bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*K+8)))).
{ rewrite HL88;rewrite Z.quot_div_nonneg by lia;replace (((row_base Input Zero H N (2*Y-Top+1))+12*K-(row_base Input Zero H N (2*Y-Top+1)))/4+8) with (3*K+8) by scalar_arithmetic;apply tail_lane_read;lia. }
assert (LR89:lane 0 t89=bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*K+8)))).
{ rewrite HL89;rewrite Z.quot_div_nonneg by lia;replace (((row_base Input Zero H N (2*Y-Top+2))+12*K-(row_base Input Zero H N (2*Y-Top+2)))/4+8) with (3*K+8) by scalar_arithmetic;apply tail_lane_read;lia. }
assert (LR90:lane 0 t90=bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*K+8)))).
{ rewrite HL90;rewrite Z.quot_div_nonneg by lia;replace (((row_base Input Zero H N (2*Y-Top+3))+12*K-(row_base Input Zero H N (2*Y-Top+3)))/4+8) with (3*K+8) by scalar_arithmetic;apply tail_lane_read;lia. }
assert (LR91:lane 0 t91=bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*K+8)))).
{ rewrite HL91;rewrite Z.quot_div_nonneg by lia;replace (((row_base Input Zero H N (2*Y-Top+4))+12*K-(row_base Input Zero H N (2*Y-Top+4)))/4+8) with (3*K+8) by scalar_arithmetic;apply tail_lane_read;lia. }
assert (LR96:forall j,0<=j<4 ->lane j t96=bits32(get F (Weights+4*(112*B+68+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR101:forall j,0<=j<4 ->lane j t101=bits32(get F (Weights+4*(112*B+72+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR106:forall j,0<=j<4 ->lane j t106=bits32(get F (Weights+4*(112*B+76+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR109:forall j,0<=j<4 ->lane j t109=bits32(get F (Weights+4*(112*B+80+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR112:forall j,0<=j<4 ->lane j t112=bits32(get F (Weights+4*(112*B+84+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR115:forall j,0<=j<4 ->lane j t115=bits32(get F (Weights+4*(112*B+88+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR118:forall j,0<=j<4 ->lane j t118=bits32(get F (Weights+4*(112*B+92+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR121:forall j,0<=j<4 ->lane j t121=bits32(get F (Weights+4*(112*B+96+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR124:forall j,0<=j<4 ->lane j t124=bits32(get F (Weights+4*(112*B+100+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR127:forall j,0<=j<4 ->lane j t127=bits32(get F (Weights+4*(112*B+104+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (LR130:forall j,0<=j<4 ->lane j t130=bits32(get F (Weights+4*(112*B+108+j)))) by (intros j Hj;eapply width_weight_read;eassumption||lia).
assert (HE:2*(K/2)=K) by (apply width_even;assumption).
split;[|split;[|split]].
- eapply reg_observes_ext;[exact HO131|];intros j Hj;rewrite fullwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
repeat rewrite LR109 by lia.
repeat rewrite LR112 by lia.
repeat rewrite LR115 by lia.
repeat rewrite LR118 by lia.
repeat rewrite LR121 by lia.
repeat rewrite LR124 by lia.
repeat rewrite LR127 by lia.
repeat rewrite LR130 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
- eapply reg_observes_ext;[exact HO132|];intros j Hj;rewrite fullwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
repeat rewrite LR109 by lia.
repeat rewrite LR112 by lia.
repeat rewrite LR115 by lia.
repeat rewrite LR118 by lia.
repeat rewrite LR121 by lia.
repeat rewrite LR124 by lia.
repeat rewrite LR127 by lia.
repeat rewrite LR130 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
- eapply reg_observes_ext;[exact HO104|];intros j Hj;rewrite lastwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
repeat rewrite LR109 by lia.
repeat rewrite LR112 by lia.
repeat rewrite LR115 by lia.
repeat rewrite LR118 by lia.
repeat rewrite LR121 by lia.
repeat rewrite LR124 by lia.
repeat rewrite LR127 by lia.
repeat rewrite LR130 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
- eapply reg_observes_ext;[exact HO105|];intros j Hj;rewrite lastwindow_raw by lia.
cbv beta iota zeta delta [order_A flat_map map seq app firstn fold_left full_step_A Z.of_nat Pos.of_succ_nat Pos.succ].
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
repeat rewrite LR109 by lia.
repeat rewrite LR112 by lia.
repeat rewrite LR115 by lia.
repeat rewrite LR118 by lia.
repeat rewrite LR121 by lia.
repeat rewrite LR124 by lia.
repeat rewrite LR127 by lia.
repeat rewrite LR130 by lia.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR0_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+0)))) in CR0_0.
repeat rewrite CR0_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR0_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+1)))) in CR0_1.
repeat rewrite CR0_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+0)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR0_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+0)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+0))+4*(3*(K-1)+2)))) in CR0_2.
repeat rewrite CR0_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR1_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+0)))) in CR1_0.
repeat rewrite CR1_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR1_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+1)))) in CR1_1.
repeat rewrite CR1_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+1)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR1_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+1)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+1))+4*(3*(K-1)+2)))) in CR1_2.
repeat rewrite CR1_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR2_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+0)))) in CR2_0.
repeat rewrite CR2_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR2_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+1)))) in CR2_1.
repeat rewrite CR2_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+2)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR2_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+2)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+2))+4*(3*(K-1)+2)))) in CR2_2.
repeat rewrite CR2_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR3_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+0)))) in CR3_0.
repeat rewrite CR3_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR3_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+1)))) in CR3_1.
repeat rewrite CR3_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+3)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR3_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+3)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+3))+4*(3*(K-1)+2)))) in CR3_2.
repeat rewrite CR3_2.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 0 HK ltac:(lia) HM ltac:(lia)) as CR4_0.
change(lane 1(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+0)))) in CR4_0.
repeat rewrite CR4_0.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 1 HK ltac:(lia) HM ltac:(lia)) as CR4_1.
change(lane 2(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+1)))) in CR4_1.
repeat rewrite CR4_1.
pose proof (width_carry_read F (row_base Input Zero H N (2*Y-Top+4)) N K 2 HK ltac:(lia) HM ltac:(lia)) as CR4_2.
change(lane 3(width_carry F (row_base Input Zero H N (2*Y-Top+4)) (3*N+3) K)=if K=?0 then 0 else bits32(get F ((row_base Input Zero H N (2*Y-Top+4))+4*(3*(K-1)+2)))) in CR4_2.
repeat rewrite CR4_2.
replace (2*(Y+1)-Top+0) with (2*Y-Top+2) by ring.
replace (2*(Y+1)-Top+1) with (2*Y-Top+3) by ring.
replace (2*(Y+1)-Top+2) with (2*Y-Top+4) by ring.
destruct (Z.eqb_spec K 0) as [HZ|HZ];[subst K|assert (HK4:4<=K) by (apply width_positive_block;assumption)].
all: repeat match goal with |- context[Z.ltb ?c 0] =>let E:=fresh in first[assert(E:Z.ltb c 0=true) by(apply Z.ltb_lt;lia)|assert(E:Z.ltb c 0=false) by(apply Z.ltb_ge;lia)];rewrite E end.
all:leaf_equal.
Qed.
Print Assumptions tail_history_raw_3.
