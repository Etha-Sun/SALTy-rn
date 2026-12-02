(* Both short-tail cases share the same two stored accumulators. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Width Require Import WidthModel.
From C04Merge Require Import MergeTail.
From C04Actual Require Import PixelRaw RegisterObservation.
From C04Tile Require Import TailRawModel.
Local Open Scope Z_scope.
Lemma tail_history_raw_short : forall (F:ROMap) (Input Zero Weights H N Top Cn Y B K:Z) (t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101:list Z),
0<=K ->Z.rem K 4=0 ->1<=N-K<=2 ->0<=B ->4*B<Cn ->merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ->
reg_observes t131 (fun j=>raw_A F Input Zero Weights H N Top Y (K/2) B j) /\
reg_observes t132 (fun j=>raw_A F Input Zero Weights H N Top (Y+1) (K/2) B j).
Proof.
intros F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HK HM HR HB HC HH.
destruct (Z.eq_dec (N-K) 1).
- exact (tail_history_raw_1 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HK HM e HB HC HH).
- exact (tail_history_raw_2 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 HK HM ltac:(lia) HB HC HH).
Qed.
Print Assumptions tail_history_raw_short.
