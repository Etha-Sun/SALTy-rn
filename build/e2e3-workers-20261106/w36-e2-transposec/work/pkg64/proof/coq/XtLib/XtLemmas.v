(* Basic lemmas about xt_gen / xt_put (adapted from the w26 package, XtBase). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Lemma Zlength_xt_gen : forall n f, 0 <= n -> Zlength (xt_gen n f) = n.
Proof.
  intros. unfold xt_gen. rewrite Zlength_correct, length_map, length_seq. lia.
Qed.

Lemma Znth_xt_gen : forall n f k, 0 <= k < n -> Znth k (xt_gen n f) 0 = f k.
Proof.
  intros. unfold xt_gen, Znth.
  rewrite (nth_indep _ 0 ((fun m : nat => f (Z.of_nat m)) 0%nat)).
  - rewrite map_nth with (d := 0%nat). rewrite seq_nth by lia. simpl. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite length_map, length_seq. lia.
Qed.

Lemma xt_gen_ext : forall (L M : list Z), Zlength L = Zlength M ->
  (forall k, 0 <= k < Zlength L -> Znth k L 0 = Znth k M 0) -> L = M.
Proof.
  intros L M Hl H.
  apply (nth_ext L M 0 0).
  - rewrite !Zlength_correct in Hl. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H.
    apply H. rewrite Zlength_correct. lia.
Qed.

Lemma xt_gen_congr : forall n f g, (forall k, 0 <= k < n -> f k = g k) -> xt_gen n f = xt_gen n g.
Proof.
  intros n f g H. unfold xt_gen. apply map_ext_in. intros a Ha.
  apply in_seq in Ha. apply H. lia.
Qed.

Lemma Zlength_xt_put : forall L i V, Zlength (xt_put L i V) = Zlength L.
Proof. intros. unfold xt_put. apply Zlength_xt_gen. apply Zlength_nonneg. Qed.

Lemma Znth_xt_put : forall L i V k, 0 <= k < Zlength L ->
  Znth k (xt_put L i V) 0 = if (i <=? k) && (k <? i + Zlength V) then Znth (k - i) V 0 else Znth k L 0.
Proof. intros. unfold xt_put. apply Znth_xt_gen. lia. Qed.

Lemma Zlength_xt_part : forall E W IN OLD bw bh is os jm ir, Zlength (xt_part E W IN OLD bw bh is os jm ir) = Zlength OLD.
Proof. intros. unfold xt_part. apply Zlength_xt_gen. apply Zlength_nonneg. Qed.

Lemma Znth_xt_part : forall E W IN OLD bw bh is os jm ir k, 0 <= k < Zlength OLD ->
  Znth k (xt_part E W IN OLD bw bh is os jm ir) 0 =
    (let j := xt_j bw os k in let r := xt_r bw os k in
     if (j <? bw) && (r / E <? bh) && xt_done W jm ir j (r / E) then Znth ((r / E) * is + E * j + r mod E) IN 0 else Znth k OLD 0).
Proof.
  intros. unfold xt_part. apply Znth_xt_gen. lia.
Qed.

(* decomposition of a byte index into (column, offset in column) *)
Lemma xt_jr : forall E bw bh os k, 1 <= E -> 1 <= bw -> 1 <= bh -> (bw = 1 \/ E * bh <= os) -> 0 <= k < xt_nout E bw bh os ->
  0 <= xt_j bw os k < bw /\ 0 <= xt_r bw os k /\ k = xt_j bw os k * os + xt_r bw os k /\
  (bw = 1 -> xt_j bw os k = 0 /\ xt_r bw os k = k) /\ (bw <> 1 -> xt_r bw os k < os).
Proof.
  intros E bw bh os k HE Hbw Hbh Hos Hk. unfold xt_j, xt_r, xt_nout in *.
  destruct (Z.eqb_spec bw 1) as [Eq | Eq].
  - subst. repeat split; lia.
  - assert (Hos' : E * bh <= os) by lia. assert (Hpos : 0 < os) by nia.
    pose proof (Z.div_mod k os ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound k os Hpos) as Hmb.
    assert (Hd0 : 0 <= k / os) by (apply Z.div_pos; lia).
    assert (Hd1 : k / os < bw) by (apply Z.div_lt_upper_bound; [lia | nia]).
    repeat split; intros; lia.
Qed.
