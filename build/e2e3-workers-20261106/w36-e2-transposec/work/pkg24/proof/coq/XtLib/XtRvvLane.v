(* Lane semantics of the x16 RVV target: the bytes stored by `vse16` (byte memory flavour) from field f of a strided segment load
   are the input bytes of the transposed column (library definitions of VektoRvv.RvvModel, byte memory C = 1, E = 2). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
Local Open Scope Z_scope.

Lemma xt_bytes_Znth : forall L p, xt_bytes L = 1 -> 0 <= Znth p L 0 < 256.
Proof.
  intros L p H. unfold xt_bytes in H.
  destruct (xt_bytesb L) eqn:Eb; [| discriminate].
  unfold xt_bytesb in Eb. rewrite forallb_forall in Eb.
  unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat p) (length L)) as [Hl | Hl].
  - pose proof (nth_In L 0 Hl) as Hin. specialize (Eb _ Hin).
    apply andb_true_iff in Eb as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
  - rewrite nth_overflow by lia. lia.
Qed.

Lemma xt_elem2 : forall L p, rv_mem_elemC 1 2 L p = Znth p L 0 mod 256 + 256 * (Znth (p + 1) L 0 mod 256).
Proof.
  intros L p. unfold rv_mem_elemC, rv_le_bytes, rv_mem_byteC, u8.
  assert (HZ : Zseq 0 (Z.to_nat 2) = 0 :: 1 :: nil) by reflexivity.
  rewrite HZ. cbn [map fold_right].
  repeat (try rewrite Z.div_1_r; try rewrite Z.mod_1_r).
  repeat (try replace (8 * 0) with 0 by lia; try rewrite Z.shiftr_0_r).
  try replace (p + 0) with p by lia. lia.
Qed.

Lemma xt_vse_lane : forall N nf f vl off IS IN T m,
  0 <= vl -> vl <= N -> 0 <= f -> f < nf -> xt_bytes IN = 1 -> 0 <= m -> m < 2 * vl ->
  Znth m (rv_vse_bytes_list 2 vl (rv_vget_list N f (rv_ustrided_tupleG 1 2 nf N vl off IS IN T))) 0 =
  Znth (off + (m / 2) * rv_decode_ustride IS + 2 * f + m mod 2) IN 0.
Proof.
  intros N nf f vl off IS IN T m Hvl HvN Hf Hfnf Hb Hm0 Hm1.
  unfold rv_vse_bytes_list. rewrite Znth_vgen by lia.
  assert (HfN : 0 <= f * N) by nia.
  assert (HfN2 : (f + 1) * N - f * N = N) by ring.
  assert (Hm2 : 0 <= m / 2 < N) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold rv_vget_list. rewrite Znth_sublist by lia.
  unfold rv_ustrided_tupleG, rv_strided_tupleG. rewrite Znth_vgen by (split; [nia | nia]).
  assert (Hq : (m / 2 + f * N) mod N = m / 2).
  { rewrite Z.add_comm. replace (f * N + m / 2) with (m / 2 + f * N) by lia. rewrite Z.mod_add by lia.
    apply Z.mod_small. split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia. }
  assert (Hd : (m / 2 + f * N) / N = f).
  { replace (m / 2 + f * N) with (m / 2 + f * N) by lia. rewrite Z.div_add by lia.
    rewrite (Z.div_small (m / 2) N) by (split; [apply Z.div_pos; lia |]; apply Z.div_lt_upper_bound; lia). lia. }
  rewrite Hq, Hd.
  destruct (Z.ltb_spec (m / 2) vl) as [Hlt | Hge]; [| exfalso; assert (m / 2 < vl) by (apply Z.div_lt_upper_bound; lia); lia].
  rewrite xt_elem2.
  set (p := off + m / 2 * rv_decode_ustride IS + 2 * f).
  pose proof (xt_bytes_Znth IN p Hb) as Hp0. pose proof (xt_bytes_Znth IN (p + 1) Hb) as Hp1.
  unfold u8.
  rewrite (Z.mod_small (Znth p IN 0) 256) by lia. rewrite (Z.mod_small (Znth (p + 1) IN 0) 256) by lia.
  assert (Hmm : m mod 2 = 0 \/ m mod 2 = 1) by (pose proof (Z.mod_pos_bound m 2 ltac:(lia)); lia).
  destruct Hmm as [H0 | H1].
  - rewrite H0, Z.pow_0_r, Z.div_1_r.
    rewrite Z.add_0_r.
    replace (Znth p IN 0 + 256 * Znth (p + 1) IN 0) with (Znth p IN 0 + Znth (p + 1) IN 0 * 256) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
  - rewrite H1, Z.pow_1_r.
    replace ((Znth p IN 0 + 256 * Znth (p + 1) IN 0) / 256) with (Znth (p + 1) IN 0).
    + apply Z.mod_small. lia.
    + apply Z.div_unique_pos with (r := Znth p IN 0); lia.
Qed.
