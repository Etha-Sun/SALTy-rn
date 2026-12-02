(* x24 RVV target (vlx1): one column per pass; `vlsseg3e8` loads 3 byte planes, `vsseg3e8` interleaves them into the output row.
   The bytes stored by the segment store are the input bytes of the transposed 3-byte elements: one strip advances xt_part by vl rows. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtPhase XtRvvLane.
From XtLibG Require Import XtRvvLaneG.
From XtLibG Require Import XtU8.
Local Open Scope Z_scope.

Lemma xt_vsseg3_lane : forall N vl off IS IN T q,
  0 <= vl -> vl <= N -> xt_bytes IN = 1 -> 0 <= q -> q < 3 * vl ->
  Znth q (rv_vsseg_list 3 N vl (rv_ustrided_tupleG 1 1 3 N vl off IS IN T)) 0 =
  Znth (off + (q / 3) * rv_decode_ustride IS + q mod 3) IN 0.
Proof.
  intros N vl off IS IN T q Hvl HvN Hb Hq0 Hq1.
  unfold rv_vsseg_list. rewrite Znth_vgen by lia.
  pose proof (Z.mod_pos_bound q 3 ltac:(lia)) as Hm.
  assert (Hqd : 0 <= q / 3 < vl) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold rv_ustrided_tupleG, rv_strided_tupleG. rewrite Znth_vgen by (split; nia).
  assert (Hi : (q mod 3 * N + q / 3) mod N = q / 3).
  { rewrite Z.add_comm. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (Hd : (q mod 3 * N + q / 3) / N = q mod 3).
  { rewrite Z.add_comm. rewrite Z.div_add by lia. rewrite (Z.div_small (q / 3) N) by lia. lia. }
  rewrite Hi, Hd.
  destruct (Z.ltb_spec (q / 3) vl) as [Hlt | Hge]; [| lia].
  rewrite xt_elem1 by assumption. f_equal. lia.
Qed.

Lemma xt_vsseg3_bytes_eq : forall N vl off IS IN T jm ir,
  0 <= vl -> vl <= N -> xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = 3 * jm + ir * IS ->
  rv_vsseg_list 3 N vl (rv_ustrided_tupleG 1 1 3 N vl off IS IN T) =
  xt_gen (3 * vl) (fun m => Znth ((ir + m / 3) * IS + 3 * (jm + 0) + m mod 3) IN 0).
Proof.
  intros N vl off IS IN T jm ir Hvl HvN Hb HIS0 HIS1 Hoff.
  apply xt_gen_ext.
  - rewrite Zlength_xt_gen by lia. unfold rv_vsseg_list. rewrite Zlength_vgen by lia. reflexivity.
  - intros k Hk. unfold rv_vsseg_list at 1 in Hk. rewrite Zlength_vgen in Hk by lia.
    rewrite xt_vsseg3_lane by (try assumption; lia).
    rewrite Znth_xt_gen by lia.
    assert (Hd : (k / 3) * rv_decode_ustride IS = (k / 3) * IS).
    { destruct HIS1 as [H | H].
      - assert (Hdec : rv_decode_ustride IS = IS).
        { unfold rv_decode_ustride. rewrite Z.mod_small by lia.
          destruct (Z.ltb_spec IS 9223372036854775808) as [H2 | H2]; [reflexivity | lia]. }
        rewrite Hdec. reflexivity.
      - assert (Hk0 : k / 3 = 0) by (apply Z.div_small; subst vl; lia). rewrite Hk0. lia. }
    rewrite Hd, Hoff. f_equal. ring.
Qed.

Lemma xt_strip24 : forall N vl off IS jm ir BW BH OS IN OLD T,
  1 <= BW -> 1 <= BH -> 3 * BH <= OS -> Zlength OLD = xt_nout 3 BW BH OS ->
  0 <= jm -> jm + 1 <= BW -> 0 <= ir -> 1 <= vl -> vl <= N -> ir + vl <= BH ->
  xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = 3 * jm + ir * IS ->
  xt_put (xt_part 3 1 IN OLD BW BH IS OS jm ir) (jm * OS + 3 * ir) (rv_vsseg_list 3 N vl (rv_ustrided_tupleG 1 1 3 N vl off IS IN T))
  = xt_part 3 1 IN OLD BW BH IS OS jm (ir + vl).
Proof.
  intros N vl off IS jm ir BW BH OS IN OLD T Hbw Hbh Hos HN Hjm Hjb Hir Hvl HvN Hirb Hb HIS0 HIS1 Hoff.
  rewrite (xt_vsseg3_bytes_eq N vl off IS IN T jm ir) by (try assumption; lia).
  rewrite <- (xt_partf_0 3 1 IN OLD BW BH IS OS jm ir vl).
  replace (jm * OS + 3 * ir) with ((jm + 0) * OS + 3 * ir) by lia.
  rewrite (xt_partf_step 3 1 IN OLD BW BH IS OS jm ir vl 0 ((jm + 0) * OS + 3 * ir)
             (xt_gen (3 * vl) (fun m => Znth ((ir + m / 3) * IS + 3 * (jm + 0) + m mod 3) IN 0)))
    by (try assumption; try lia; try (right; lia); reflexivity).
  change (0 + 1) with 1.
  apply (xt_partf_full 3 1 IN OLD BW BH IS OS jm ir vl); lia.
Qed.
