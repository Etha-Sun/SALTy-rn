(* Loop-level facts of the transpose units: initial / advanced / final states of xt_part. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Lemma xt_gen_id : forall (L : list Z), xt_gen (Zlength L) (fun k => Znth k L 0) = L.
Proof.
  intros L. symmetry. apply xt_gen_ext.
  - rewrite Zlength_xt_gen by apply Zlength_nonneg. reflexivity.
  - intros k Hk. rewrite Znth_xt_gen by lia. reflexivity.
Qed.

Lemma xt_j_nonneg : forall bw os k, 0 <= k -> 0 <= os -> 0 <= xt_j bw os k.
Proof.
  intros. unfold xt_j. destruct (bw =? 1); [lia |].
  destruct (Z.eq_dec os 0) as [E | E]; [subst; rewrite Zdiv_0_r; lia | apply Z.div_pos; lia].
Qed.

Lemma xt_r_nonneg : forall bw os k, 0 <= k -> 0 <= os -> 0 <= xt_r bw os k.
Proof.
  intros. unfold xt_r. destruct (bw =? 1); [lia |].
  destruct (Z.eq_dec os 0) as [E | E].
  - subst. rewrite Zmod_0_r. lia.
  - apply Z.mod_pos_bound. lia.
Qed.

Lemma xt_part_zero : forall E W IN OLD bw bh is os, 1 <= E -> 0 <= os -> 0 <= W ->
  xt_part E W IN OLD bw bh is os 0 0 = OLD.
Proof.
  intros E W IN OLD bw bh is os HE Hos HW. unfold xt_part.
  rewrite <- (xt_gen_id OLD) at 2. apply xt_gen_congr. intros k Hk.
  pose proof (xt_j_nonneg bw os k ltac:(lia) Hos). pose proof (xt_r_nonneg bw os k ltac:(lia) Hos).
  unfold xt_done.
  assert (E1 : (xt_j bw os k <? 0) = false) by (apply Z.ltb_ge; lia).
  assert (E3 : (xt_r bw os k / E <? 0) = false).
  { apply Z.ltb_ge. apply Z.div_pos; lia. }
  rewrite E1, E3. simpl. rewrite andb_false_r. rewrite andb_false_r. reflexivity.
Qed.

(* one more full column group: all rows of the group are done *)
Lemma xt_part_adv : forall E W IN OLD bw bh is os jm, 1 <= E -> 0 <= os -> 0 <= W ->
  xt_part E W IN OLD bw bh is os jm bh = xt_part E W IN OLD bw bh is os (jm + W) 0.
Proof.
  intros E W IN OLD bw bh is os jm HE Hos HW. unfold xt_part. apply xt_gen_congr. intros k Hk.
  pose proof (xt_r_nonneg bw os k ltac:(lia) Hos) as Hr0.
  assert (Hi0 : 0 <= xt_r bw os k / E) by (apply Z.div_pos; lia).
  destruct (xt_j bw os k <? bw); [| reflexivity].
  destruct (xt_r bw os k / E <? bh) eqn:Ei; [| reflexivity].
  apply Z.ltb_lt in Ei.
  assert (Hc : xt_done W jm bh (xt_j bw os k) (xt_r bw os k / E) = xt_done W (jm + W) 0 (xt_j bw os k) (xt_r bw os k / E)).
  { apply eq_true_iff_eq. unfold xt_done. rewrite !orb_true_iff, !andb_true_iff, !Z.ltb_lt. lia. }
  rewrite Hc. reflexivity.
Qed.

(* every column is done once jm >= bw (the result of the whole kernel) *)
Lemma xt_part_final : forall E W IN OLD bw bh is os jm, bw <= jm ->
  xt_part E W IN OLD bw bh is os jm 0 = xt_result E IN OLD bw bh is os.
Proof.
  intros E W IN OLD bw bh is os jm Hjm. unfold xt_result. unfold xt_part. cbv zeta. apply xt_gen_congr. intros k Hk.
  destruct (xt_j bw os k <? bw) eqn:Ej; [| reflexivity].
  apply Z.ltb_lt in Ej.
  assert (Hc : forall W' jm', jm' = jm \/ jm' = bw -> xt_done W' jm' 0 (xt_j bw os k) (xt_r bw os k / E) = true).
  { intros W' jm' [H | H]; unfold xt_done; subst; apply orb_true_iff; left; apply Z.ltb_lt; lia. }
  rewrite (Hc W jm (or_introl eq_refl)). rewrite (Hc 1 bw (or_intror eq_refl)). reflexivity.
Qed.
