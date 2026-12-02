(* Geometry of one strip of the RVV transpose: the output after k of the stores of one strip (field f done = columns jm .. jm+f-1,
   rows ir .. ir+vl-1 written) and the step lemma used by the proofs of the RVV targets (one `vse` of vl elements). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_cond (W jm ir vl f j i : Z) : bool := xt_done W jm ir j i || ((j <? jm + f) && (i <? ir + vl)).

Definition xt_partf (E W : Z) (IN OLD : list Z) (bw bh is os jm ir vl f : Z) : list Z :=
  xt_gen (Zlength OLD) (fun k =>
    let j := xt_j bw os k in
    let r := xt_r bw os k in
    if (j <? bw) && (r / E <? bh) && xt_cond W jm ir vl f j (r / E) then Znth ((r / E) * is + E * j + r mod E) IN 0 else Znth k OLD 0).

Lemma Zlength_xt_partf : forall E W IN OLD bw bh is os jm ir vl f, Zlength (xt_partf E W IN OLD bw bh is os jm ir vl f) = Zlength OLD.
Proof. intros. unfold xt_partf. apply Zlength_xt_gen. apply Zlength_nonneg. Qed.

Lemma Znth_xt_partf : forall E W IN OLD bw bh is os jm ir vl f k, 0 <= k < Zlength OLD ->
  Znth k (xt_partf E W IN OLD bw bh is os jm ir vl f) 0 =
    (let j := xt_j bw os k in let r := xt_r bw os k in
     if (j <? bw) && (r / E <? bh) && xt_cond W jm ir vl f j (r / E) then Znth ((r / E) * is + E * j + r mod E) IN 0 else Znth k OLD 0).
Proof. intros. unfold xt_partf. apply Znth_xt_gen. lia. Qed.

Lemma xt_cond_0 : forall W jm ir vl j i, xt_cond W jm ir vl 0 j i = xt_done W jm ir j i.
Proof.
  intros. unfold xt_cond, xt_done. apply eq_true_iff_eq.
  rewrite !orb_true_iff, !andb_true_iff, !Z.ltb_lt. lia.
Qed.

Lemma xt_partf_0 : forall E W IN OLD bw bh is os jm ir vl,
  xt_partf E W IN OLD bw bh is os jm ir vl 0 = xt_part E W IN OLD bw bh is os jm ir.
Proof.
  intros. unfold xt_partf, xt_part. apply xt_gen_congr. intros k Hk. rewrite xt_cond_0. reflexivity.
Qed.

(* when all W fields are done the strip is complete: columns jm .. jm+W-1 have rows < ir + vl *)
Lemma xt_cond_full : forall W jm ir vl j i, 0 <= vl -> xt_cond W jm ir vl W j i = xt_done W jm (ir + vl) j i.
Proof.
  intros. unfold xt_cond, xt_done. apply eq_true_iff_eq.
  rewrite !orb_true_iff, !andb_true_iff, !Z.ltb_lt. lia.
Qed.

Lemma xt_partf_full : forall E W IN OLD bw bh is os jm ir vl, 0 <= vl ->
  xt_partf E W IN OLD bw bh is os jm ir vl W = xt_part E W IN OLD bw bh is os jm (ir + vl).
Proof.
  intros. unfold xt_partf, xt_part. apply xt_gen_congr. intros k Hk. rewrite xt_cond_full by assumption. reflexivity.
Qed.

(* the last group may have fewer than W columns (nf = bw - jm): the missing columns are not cells of the transpose *)
Lemma xt_partf_nf : forall E W IN OLD bw bh is os jm ir vl nf, 0 <= vl -> 0 <= nf -> nf <= W -> jm + nf >= bw ->
  xt_partf E W IN OLD bw bh is os jm ir vl nf = xt_part E W IN OLD bw bh is os jm (ir + vl).
Proof.
  intros. unfold xt_partf, xt_part. apply xt_gen_congr. intros k Hk.
  destruct (Z.ltb_spec (xt_j bw os k) bw) as [Hj | Hj]; [| reflexivity].
  assert (xt_cond W jm ir vl nf (xt_j bw os k) (xt_r bw os k / E) = xt_done W jm (ir + vl) (xt_j bw os k) (xt_r bw os k / E)) as ->.
  { unfold xt_cond, xt_done. apply eq_true_iff_eq. rewrite !orb_true_iff, !andb_true_iff, !Z.ltb_lt. lia. }
  reflexivity.
Qed.

Lemma xt_partf_step : forall E W IN OLD bw bh is os jm ir vl f D V,
  1 <= E -> 1 <= bw -> 1 <= bh -> (bw = 1 \/ E * bh <= os) -> Zlength OLD = xt_nout E bw bh os ->
  0 <= jm -> 0 <= ir -> 1 <= vl -> ir + vl <= bh -> 0 <= f -> f < W -> jm + f < bw ->
  D = (jm + f) * os + E * ir ->
  V = xt_gen (E * vl) (fun m => Znth ((ir + m / E) * is + E * (jm + f) + m mod E) IN 0) ->
  xt_put (xt_partf E W IN OLD bw bh is os jm ir vl f) D V = xt_partf E W IN OLD bw bh is os jm ir vl (f + 1).
Proof.
  intros E W IN OLD bw bh is os jm ir vl f D V HE Hbw Hbh Hos HN Hjm Hir Hvl Hirb Hf HfW Hjf HD HV.
  apply xt_gen_ext.
  - rewrite Zlength_xt_put, !Zlength_xt_partf. reflexivity.
  - rewrite Zlength_xt_put, Zlength_xt_partf. intros k Hk.
    assert (HVl : Zlength V = E * vl) by (rewrite HV; apply Zlength_xt_gen; nia).
    rewrite Znth_xt_put by (rewrite Zlength_xt_partf; lia).
    rewrite HVl.
    rewrite Znth_xt_partf by lia.
    rewrite Znth_xt_partf by lia.
    pose proof (xt_jr E bw bh os k HE Hbw Hbh Hos ltac:(rewrite <- HN; exact Hk)) as (Hj & Hr & Hk' & Hb1 & Hb2).
    set (j := xt_j bw os k) in *. set (r := xt_r bw os k) in *.
    assert (Hos' : bw = 1 \/ E * bh <= os) by exact Hos.
    assert (Hbey : ~ (D <= k < D + E * vl) ->
              xt_cond W jm ir vl (f + 1) j (r / E) = xt_cond W jm ir vl f j (r / E)).
    { intros Hout.
      assert (Hnot : ~ (j = jm + f /\ E * ir <= r /\ r < E * (ir + vl))).
      { intros (A & B & C). apply Hout.
        assert (Hke : k = (jm + f) * os + r).
        { destruct (Z.eq_dec bw 1) as [Ebw | Ebw].
          - destruct (Hb1 Ebw) as [H1 H2]. assert (jm + f = 0) by lia. rewrite H, Z.mul_0_l. lia.
          - rewrite <- A. exact Hk'. }
        assert (E * (ir + vl) = E * ir + E * vl) by ring.
        rewrite HD. split; lia. }
      apply eq_true_iff_eq. unfold xt_cond, xt_done. rewrite !orb_true_iff, !andb_true_iff, !Z.ltb_lt.
      split; [| lia].
      intros [[A | A] | A]; [lia | lia | ].
      destruct A as [A1 A2].
      destruct (Z.eq_dec j (jm + f)) as [Ej | Ej]; [| lia].
      destruct (Z.lt_ge_cases (r / E) ir) as [Hlt | Hge]; [lia |].
      exfalso. apply Hnot. split; [exact Ej |]. split.
      - pose proof (Z.mul_div_le r E ltac:(lia)). nia.
      - assert (r / E < ir + vl) by lia.
        pose proof (Z.div_mod r E ltac:(lia)). pose proof (Z.mod_pos_bound r E ltac:(lia)). nia. }
    destruct (Z.leb_spec D k) as [HDk | HDk]; destruct (Z.ltb_spec k (D + E * vl)) as [HkD | HkD]; simpl.
    + (* k inside the strip put: j = jm + f, E*ir <= r < E*(ir+vl) *)
      assert (Hjeq : j = jm + f /\ E * ir <= r /\ r < E * (ir + vl)).
      { destruct (Z.eq_dec bw 1) as [Ebw | Ebw].
        - destruct (Hb1 Ebw) as [H1 H2].
          assert (Hz : jm + f = 0) by lia. rewrite Hz, Z.mul_0_l in HD.
          assert (E * (ir + vl) = E * ir + E * vl) by ring.
          split; [lia|]. split; lia.
        - assert (E * (ir + vl) <= os) by nia.
          assert (Hrlt : r < os) by (apply Hb2; assumption).
          assert (E * ir <= r /\ r < E * (ir + vl)) as Hq.
          { assert (Hjk : k = j * os + r) by exact Hk'.
            destruct (Z.lt_trichotomy j (jm + f)) as [Hl | [He | Hg]].
            - exfalso. assert (j * os + r < (jm + f) * os) by nia. nia.
            - split; nia.
            - exfalso. assert ((jm + f + 1) * os <= j * os) by nia. nia. }
          split; [|exact Hq].
          destruct (Z.lt_trichotomy j (jm + f)) as [Hl | [He | Hg]].
          + exfalso. assert (j * os + r < (jm + f) * os) by nia. nia.
          + exact He.
          + exfalso. assert ((jm + f + 1) * os <= j * os) by nia. nia. }
      destruct Hjeq as (Hje & Hr1 & Hr2).
      rewrite HV. rewrite Znth_xt_gen by (split; nia).
      assert (Hq : (k - D) / E = r / E - ir /\ (k - D) mod E = r mod E).
      { assert (k - D = r - E * ir) by nia.
        rewrite H. split.
        - replace (r - E * ir) with (r + (- ir) * E) by lia. rewrite Z.div_add by lia. lia.
        - replace (r - E * ir) with (r + (- ir) * E) by lia. rewrite Z.mod_add by lia. reflexivity. }
      destruct Hq as [Hq1 Hq2]. rewrite Hq1, Hq2.
      assert (Hri : r / E < ir + vl) by (apply Z.div_lt_upper_bound; lia).
      assert (Hri2 : ir <= r / E) by (apply Z.div_le_lower_bound; lia).
      assert (Hrb : r / E < bh) by lia.
      replace (ir + (r / E - ir)) with (r / E) by lia.
      rewrite Hje.
      assert (Hc : xt_cond W jm ir vl (f + 1) (jm + f) (r / E) = true).
      { unfold xt_cond. apply orb_true_iff. right. apply andb_true_iff. split; apply Z.ltb_lt; lia. }
      assert (Hjl : (jm + f <? bw) = true) by (apply Z.ltb_lt; lia).
      assert (Hrl : (r / E <? bh) = true) by (apply Z.ltb_lt; lia).
      rewrite Hc, Hjl, Hrl. simpl. reflexivity.
    + (* k not inside the strip put *)
      rewrite (Hbey ltac:(lia)). reflexivity.
    + rewrite (Hbey ltac:(lia)). reflexivity.
    + lia.
Qed.
