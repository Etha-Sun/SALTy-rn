(* Lane semantics of the RVV transpose targets for ANY element size E (bytes), byte-memory flavour (C = 1): the bytes stored by `vse<8E>`
   from field f of a strided segment load are the input bytes of the transposed column.  Generalises XtLib/XtRvvLane.v (E = 2). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane.
Local Open Scope Z_scope.

Lemma le_bytes_nth : forall (g : Z -> Z) n s, (forall i, s <= i < s + Z.of_nat n -> 0 <= g i < 256) ->
  forall k, 0 <= k < Z.of_nat n -> (rv_le_bytes (map g (Zseq s n)) / 256 ^ k) mod 256 = g (s + k).
Proof.
  induction n as [| n IH]; intros s Hg k Hk; [lia |].
  cbn [Zseq map]. unfold rv_le_bytes at 1. cbn [fold_right].
  change (fold_right (fun b acc : Z => b + 256 * acc) 0 (map g (Zseq (Z.succ s) n))) with (rv_le_bytes (map g (Zseq (s + 1) n))).
  set (X := rv_le_bytes (map g (Zseq (s + 1) n))).
  assert (Hg0 : 0 <= g s < 256) by (apply Hg; lia).
  destruct (Z.eq_dec k 0) as [H0 | Hne].
  - subst k. rewrite Z.pow_0_r, Z.div_1_r. replace (g s + 256 * X) with (g s + X * 256) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. f_equal. lia.
  - assert (Hk1 : 0 <= k - 1 < Z.of_nat n) by lia.
    replace (256 ^ k) with (256 * 256 ^ (k - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    rewrite <- Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
    replace (g s + 256 * X) with (g s + X * 256) by lia.
    rewrite Z.div_add by lia. rewrite (Z.div_small (g s) 256) by lia. rewrite Z.add_0_l.
    unfold X. rewrite (IH (s + 1)) by (try lia; intros i Hi; apply Hg; lia). f_equal. lia.
Qed.

Lemma xt_elemE_byte : forall E L p k, xt_bytes L = 1 -> 0 <= k < E -> (rv_mem_elemC 1 E L p / 256 ^ k) mod 256 = Znth (p + k) L 0.
Proof.
  intros E L p k Hb Hk.
  unfold rv_mem_elemC.
  assert (Hg : forall i, 0 + 0 <= i < 0 + Z.of_nat (Z.to_nat E) -> 0 <= (fun i => rv_mem_byteC 1 L (p + i)) i < 256).
  { intros i Hi. unfold rv_mem_byteC, u8. rewrite Z.div_1_r, Z.mod_1_r, Z.mul_0_r, Z.shiftr_0_r.
    split; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia]. }
  pose proof (le_bytes_nth (fun i => rv_mem_byteC 1 L (p + i)) (Z.to_nat E) 0 Hg k ltac:(rewrite Z2Nat.id by lia; lia)) as H.
  cbv beta in H. rewrite H. unfold rv_mem_byteC, u8. rewrite Z.div_1_r, Z.mod_1_r, Z.mul_0_r, Z.shiftr_0_r.
  replace (p + (0 + k)) with (p + k) by lia.
  pose proof (xt_bytes_Znth L (p + k) Hb). apply Z.mod_small. lia.
Qed.

Lemma xt_vse_laneE : forall E N nf f vl off IS IN T m,
  1 <= E -> 0 <= vl -> vl <= N -> 0 <= f -> f < nf -> xt_bytes IN = 1 -> 0 <= m -> m < E * vl ->
  Znth m (rv_vse_bytes_list E vl (rv_vget_list N f (rv_ustrided_tupleG 1 E nf N vl off IS IN T))) 0 =
  Znth (off + (m / E) * rv_decode_ustride IS + E * f + m mod E) IN 0.
Proof.
  intros E N nf f vl off IS IN T m HE Hvl HvN Hf Hfnf Hb Hm0 Hm1.
  unfold rv_vse_bytes_list. rewrite Znth_vgen by lia.
  assert (HfN : 0 <= f * N) by nia.
  assert (Hm2 : 0 <= m / E < vl) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hm2N : 0 <= m / E < N) by lia.
  unfold rv_vget_list. rewrite Znth_sublist by lia.
  unfold rv_ustrided_tupleG, rv_strided_tupleG. rewrite Znth_vgen by (split; nia).
  assert (Hq : (m / E + f * N) mod N = m / E).
  { rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (Hd : (m / E + f * N) / N = f).
  { rewrite Z.div_add by lia. rewrite (Z.div_small (m / E) N) by lia. lia. }
  replace (f * N + m / E) with (m / E + f * N) by lia.
  rewrite Hq, Hd.
  destruct (Z.ltb_spec (m / E) vl) as [Hlt | Hge]; [| lia].
  pose proof (Z.mod_pos_bound m E ltac:(lia)) as Hmod.
  pose proof (xt_elemE_byte E IN (off + m / E * rv_decode_ustride IS + E * f) (m mod E) Hb Hmod) as Hb1.
  unfold u8. rewrite Hb1. f_equal; try lia.
Qed.
