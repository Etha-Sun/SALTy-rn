(* E = 1 strip lemmas in terms of `rv_vse_u8_list` (the store list of the e8 contracts, no u8 reduction): lane lemma, one `vse8` step,
   and the nf = 1..4 strips.  Same statements as XtLibG/XtStripG.v / XtStrip2G.v for E = 1. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtPhase XtRvvLane XtStrip.
From XtLibG Require Import XtRvvLaneG XtStripG.
Local Open Scope Z_scope.

Lemma xt_elem1 : forall L p, xt_bytes L = 1 -> rv_mem_elemC 1 1 L p = Znth p L 0.
Proof.
  intros L p Hb. unfold rv_mem_elemC, rv_le_bytes, rv_mem_byteC, u8.
  assert (HZ : Zseq 0 (Z.to_nat 1) = 0 :: nil) by reflexivity. rewrite HZ. cbn [map fold_right].
  rewrite Z.div_1_r, Z.mod_1_r, Z.mul_0_r, Z.shiftr_0_r, Z.add_0_r, Z.add_0_r.
  pose proof (xt_bytes_Znth L p Hb). rewrite Z.mod_small by lia. lia.
Qed.

Lemma xt_vse_lane_u8 : forall N nf f vl off IS IN T m,
  0 <= vl -> vl <= N -> 0 <= f -> f < nf -> xt_bytes IN = 1 -> 0 <= m -> m < vl ->
  Znth m (rv_vse_u8_list vl (rv_vget_list N f (rv_ustrided_tupleG 1 1 nf N vl off IS IN T))) 0 =
  Znth (off + m * rv_decode_ustride IS + f) IN 0.
Proof.
  intros N nf f vl off IS IN T m Hvl HvN Hf Hfnf Hb Hm0 Hm1.
  unfold rv_vse_u8_list. rewrite Znth_vgen by lia.
  assert (HfN : 0 <= f * N) by nia.
  unfold rv_vget_list. rewrite Znth_sublist by lia.
  unfold rv_ustrided_tupleG, rv_strided_tupleG. rewrite Znth_vgen by (split; nia).
  assert (Hq : (m + f * N) mod N = m).
  { rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (Hd : (m + f * N) / N = f).
  { rewrite Z.div_add by lia. rewrite (Z.div_small m N) by lia. lia. }
  replace (f * N + m) with (m + f * N) by lia.
  rewrite Hq, Hd.
  destruct (Z.ltb_spec m vl) as [Hlt | Hge]; [| lia].
  rewrite xt_elem1 by assumption. f_equal. lia.
Qed.

Lemma xt_vse_bytes_eq_u8 : forall N nf f vl off IS IN T jm ir,
  0 <= vl -> vl <= N -> 0 <= f -> f < nf -> xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = jm + ir * IS ->
  rv_vse_u8_list vl (rv_vget_list N f (rv_ustrided_tupleG 1 1 nf N vl off IS IN T)) =
  xt_gen (1 * vl) (fun m => Znth ((ir + m / 1) * IS + 1 * (jm + f) + m mod 1) IN 0).
Proof.
  intros N nf f vl off IS IN T jm ir Hvl HvN Hf Hfnf Hb HIS0 HIS1 Hoff.
  apply xt_gen_ext.
  - rewrite Zlength_xt_gen by lia. unfold rv_vse_u8_list. rewrite Zlength_vgen by lia. lia.
  - intros k Hk. unfold rv_vse_u8_list at 1 in Hk. rewrite Zlength_vgen in Hk by lia.
    rewrite xt_vse_lane_u8 by (try assumption; lia).
    rewrite Znth_xt_gen by lia.
    assert (Hd : k * rv_decode_ustride IS = k * IS).
    { destruct HIS1 as [H | H].
      - assert (Hdec : rv_decode_ustride IS = IS).
        { unfold rv_decode_ustride. rewrite Z.mod_small by lia.
          destruct (Z.ltb_spec IS 9223372036854775808) as [H2 | H2]; [reflexivity | lia]. }
        rewrite Hdec. reflexivity.
      - assert (Hk0 : k = 0) by lia. rewrite Hk0. lia. }
    rewrite Hd, Hoff, Z.div_1_r, Z.mod_1_r. f_equal. ring.
Qed.

Lemma xt_vse_step_u8 : forall N nf f vl off IS IN OLD bw bh os jm ir T,
  1 <= bw -> 1 <= bh -> (bw = 1 \/ 1 * bh <= os) -> Zlength OLD = xt_nout 1 bw bh os ->
  0 <= jm -> 0 <= ir -> 1 <= vl -> vl <= N -> ir + vl <= bh -> 0 <= f -> f < 4 -> f < nf -> jm + f < bw ->
  xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = jm + ir * IS ->
  xt_put (xt_partf 1 4 IN OLD bw bh IS os jm ir vl f) ((jm + f) * os + ir)
         (rv_vse_u8_list vl (rv_vget_list N f (rv_ustrided_tupleG 1 1 nf N vl off IS IN T)))
  = xt_partf 1 4 IN OLD bw bh IS os jm ir vl (f + 1).
Proof.
  intros N nf f vl off IS IN OLD bw bh os jm ir T Hbw Hbh Hos HN Hjm Hir Hvl HvN Hirb Hf HfW Hfnf Hjf Hb HIS0 HIS1 Hoff.
  rewrite (xt_vse_bytes_eq_u8 N nf f vl off IS IN T jm ir) by (try assumption; lia).
  apply xt_partf_step; try assumption; try lia; reflexivity.
Qed.

Notation xt_W N nf f vl off IS IN T := (rv_vse_u8_list vl (rv_vget_list N f (rv_ustrided_tupleG 1 1 nf N vl off IS IN T))).

Section Strip.
Variables N vl off IS jm ir BW BH OS : Z.
Variables IN OLD T : list Z.

Hypothesis Hbw : 1 <= BW.
Hypothesis Hbh : 1 <= BH.
Hypothesis Hos : BW = 1 \/ 1 * BH <= OS.
Hypothesis HN : Zlength OLD = xt_nout 1 BW BH OS.
Hypothesis Hjm : 0 <= jm.
Hypothesis Hir : 0 <= ir.
Hypothesis Hvl : 1 <= vl.
Hypothesis HvN : vl <= N.
Hypothesis Hirb : ir + vl <= BH.
Hypothesis Hb : xt_bytes IN = 1.
Hypothesis HIS0 : 0 <= IS.
Hypothesis HIS1 : IS < 2 ^ 63 \/ vl = 1.
Hypothesis Hoff : off = jm + ir * IS.

Local Ltac step f nf :=
  rewrite (xt_vse_step_u8 N nf f vl off IS IN OLD BW BH OS jm ir T Hbw Hbh Hos HN Hjm Hir Hvl HvN Hirb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hb HIS0 HIS1 Hoff).

Lemma xt_strip1U : jm + 1 = BW ->
  xt_put (xt_part 1 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + ir) (xt_W N 1 0 vl off IS IN T)
  = xt_part 1 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 1 4 IN OLD BW BH IS OS jm ir vl).
  step 0 1. change (0 + 1) with 1.
  apply (xt_partf_nf 1 4 IN OLD BW BH IS OS jm ir vl 1); lia.
Qed.

Lemma xt_strip2U : jm + 2 = BW ->
  xt_put (xt_put (xt_part 1 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + ir) (xt_W N 2 0 vl off IS IN T))
    ((jm + 1) * OS + ir) (xt_W N 2 1 vl off IS IN T)
  = xt_part 1 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 1 4 IN OLD BW BH IS OS jm ir vl).
  step 0 2. change (0 + 1) with 1. step 1 2. change (1 + 1) with 2.
  apply (xt_partf_nf 1 4 IN OLD BW BH IS OS jm ir vl 2); lia.
Qed.

Lemma xt_strip3U : jm + 3 = BW ->
  xt_put (xt_put (xt_put (xt_part 1 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + ir) (xt_W N 3 0 vl off IS IN T))
    ((jm + 1) * OS + ir) (xt_W N 3 1 vl off IS IN T)) ((jm + 2) * OS + ir) (xt_W N 3 2 vl off IS IN T)
  = xt_part 1 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 1 4 IN OLD BW BH IS OS jm ir vl).
  step 0 3. change (0 + 1) with 1. step 1 3. change (1 + 1) with 2. step 2 3. change (2 + 1) with 3.
  apply (xt_partf_nf 1 4 IN OLD BW BH IS OS jm ir vl 3); lia.
Qed.

Lemma xt_strip4U : jm + 4 <= BW ->
  xt_put (xt_put (xt_put (xt_put (xt_part 1 4 IN OLD BW BH IS OS jm ir) ((jm + 0) * OS + ir) (xt_W N 4 0 vl off IS IN T))
    ((jm + 1) * OS + ir) (xt_W N 4 1 vl off IS IN T)) ((jm + 2) * OS + ir) (xt_W N 4 2 vl off IS IN T))
    ((jm + 3) * OS + ir) (xt_W N 4 3 vl off IS IN T)
  = xt_part 1 4 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros H. rewrite <- (xt_partf_0 1 4 IN OLD BW BH IS OS jm ir vl).
  step 0 4. change (0 + 1) with 1. step 1 4. change (1 + 1) with 2. step 2 4. change (2 + 1) with 3. step 3 4. change (3 + 1) with 4.
  apply (xt_partf_full 1 4 IN OLD BW BH IS OS jm ir vl); lia.
Qed.
End Strip.

(* nf = 1: vlse stores the register itself; the register is the first (only) field of the tuple *)
Lemma xt_vse1U : forall N vl off IS IN T, 0 <= N ->
  rv_vse_u8_list vl (rv_ustrided_tupleG 1 1 1 N vl off IS IN T) = xt_W N 1 0 vl off IS IN T.
Proof.
  intros N vl off IS IN T HN. unfold rv_vget_list.
  replace (0 * N) with 0 by lia. replace ((0 + 1) * N) with N by lia.
  rewrite sublist_self; [reflexivity |].
  unfold rv_ustrided_tupleG. rewrite Zlength_strided_tupleG by lia. lia.
Qed.
