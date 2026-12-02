(* The strip of an RVV transpose target (element size E) for nf = 1..4 columns: nf chained vse stores turn xt_part (rows < ir) into
   xt_part (rows < ir + vl).  Generalises XtLib/XtStrip2.v (E = 2). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtPhase XtRvvLane XtStrip.
From XtLibG Require Import XtRvvLaneG XtStripG.
Local Open Scope Z_scope.

Notation xt_W E N nf f vl off IS IN T := (rv_vse_bytes_list E vl (rv_vget_list N f (rv_ustrided_tupleG 1 E nf N vl off IS IN T))).

Section Strip.
Variables E N vl off IS jm ir BW BH OS : Z.
Variables IN OLD T : list Z.

Hypothesis HE : 1 <= E.
Hypothesis Hbw : 1 <= BW.
Hypothesis Hbh : 1 <= BH.
Hypothesis Hos : BW = 1 \/ E * BH <= OS.
Hypothesis HN : Zlength OLD = xt_nout E BW BH OS.
Hypothesis Hjm : 0 <= jm.
Hypothesis Hir : 0 <= ir.
Hypothesis Hvl : 1 <= vl.
Hypothesis HvN : vl <= N.
Hypothesis Hirb : ir + vl <= BH.
Hypothesis Hb : xt_bytes IN = 1.
Hypothesis HIS0 : 0 <= IS.
Hypothesis HIS1 : IS < 2 ^ 63 \/ vl = 1.
Hypothesis Hoff : off = E * jm + ir * IS.

Local Ltac step f nf :=
  rewrite (xt_vse_stepE E N nf f vl off IS IN OLD BW BH OS jm ir T HE Hbw Hbh Hos HN Hjm Hir Hvl HvN Hirb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hb HIS0 HIS1 Hoff).

Lemma xt_strip1E : jm + 1 = BW ->
  xt_put (xt_part E 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + E * ir) (xt_W E N 1 0 vl off IS IN T)
  = xt_part E 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 E 4 IN OLD BW BH IS OS jm ir vl).
  step 0 1. change (0 + 1) with 1.
  apply (xt_partf_nf E 4 IN OLD BW BH IS OS jm ir vl 1); lia.
Qed.

Lemma xt_strip2E : jm + 2 = BW ->
  xt_put (xt_put (xt_part E 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + E * ir) (xt_W E N 2 0 vl off IS IN T))
    ((jm + 1) * OS + E * ir) (xt_W E N 2 1 vl off IS IN T)
  = xt_part E 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 E 4 IN OLD BW BH IS OS jm ir vl).
  step 0 2. change (0 + 1) with 1. step 1 2. change (1 + 1) with 2.
  apply (xt_partf_nf E 4 IN OLD BW BH IS OS jm ir vl 2); lia.
Qed.

Lemma xt_strip3E : jm + 3 = BW ->
  xt_put (xt_put (xt_put (xt_part E 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + E * ir) (xt_W E N 3 0 vl off IS IN T))
    ((jm + 1) * OS + E * ir) (xt_W E N 3 1 vl off IS IN T)) ((jm + 2) * OS + E * ir) (xt_W E N 3 2 vl off IS IN T)
  = xt_part E 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 E 4 IN OLD BW BH IS OS jm ir vl).
  step 0 3. change (0 + 1) with 1. step 1 3. change (1 + 1) with 2. step 2 3. change (2 + 1) with 3.
  apply (xt_partf_nf E 4 IN OLD BW BH IS OS jm ir vl 3); lia.
Qed.

Lemma xt_strip4E : jm + 4 <= BW ->
  xt_put (xt_put (xt_put (xt_put (xt_part E 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + E * ir) (xt_W E N 4 0 vl off IS IN T))
    ((jm + 1) * OS + E * ir) (xt_W E N 4 1 vl off IS IN T)) ((jm + 2) * OS + E * ir) (xt_W E N 4 2 vl off IS IN T))
    ((jm + 3) * OS + E * ir) (xt_W E N 4 3 vl off IS IN T)
  = xt_part E 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 E 4 IN OLD BW BH IS OS jm ir vl).
  step 0 4. change (0 + 1) with 1. step 1 4. change (1 + 1) with 2. step 2 4. change (2 + 1) with 3. step 3 4. change (3 + 1) with 4.
  apply (xt_partf_full E 4 IN OLD BW BH IS OS jm ir vl); lia.
Qed.
End Strip.

(* nf = 1: vlse stores the register itself; the register is the first (only) field of the tuple *)
Lemma xt_vse1E : forall E N vl off IS IN T, 0 <= N ->
  rv_vse_bytes_list E vl (rv_ustrided_tupleG 1 E 1 N vl off IS IN T) = xt_W E N 1 0 vl off IS IN T.
Proof.
  intros E N vl off IS IN T HN. unfold rv_vget_list.
  replace (0 * N) with 0 by lia. replace ((0 + 1) * N) with N by lia.
  rewrite sublist_self; [reflexivity |].
  unfold rv_ustrided_tupleG. rewrite Zlength_strided_tupleG by lia. lia.
Qed.
