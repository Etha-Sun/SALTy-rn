(* Readable mixed windows: the established R47-style external-load abstraction.
   None is not converted to a full input cell. Unknown output bytes have only range bounds. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations.
Local Open Scope Z_scope.
Definition relb_ld1_u8_mix (idx : Z) (S : list (option Z)) (R : list Z) : bool :=
  (Zlength R =? 8) && forall_lanes 8 (fun j =>
    (0 <=? lane j R) && (lane j R <? 256) &&
    (match Znth (idx+j) S None with Some v => lane j R =? w8 v | None => true end)).
Definition n_vld1_u8_mix_rel (idx : Z) (S : list (option Z)) (R : list Z) : Prop :=
  relb_ld1_u8_mix idx S R = true.
Lemma ld1_u8_mix_length : forall idx S R,
  n_vld1_u8_mix_rel idx S R -> Zlength R = 8.
Proof. intros idx S R H. apply andb_true_iff in H. apply Z.eqb_eq. tauto. Qed.
Lemma ld1_u8_mix_bounds : forall idx S R j, 0 <= j < 8 ->
  n_vld1_u8_mix_rel idx S R -> 0 <= lane j R < 256.
Proof.
 intros idx S R j Hj H. apply andb_true_iff in H. destruct H as [_ H].
 rewrite forall_lanes_iff in H. specialize (H j Hj). apply andb_true_iff in H.
 destruct H as [H _]. apply andb_true_iff in H. destruct H as [H1 H2].
 apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma ld1_u8_mix_some_lane : forall idx S R j v, 0 <= j < 8 ->
  Znth (idx+j) S None = Some v -> n_vld1_u8_mix_rel idx S R -> lane j R = w8 v.
Proof.
 intros idx S R j v Hj HS H. apply andb_true_iff in H. destruct H as [_ H].
 rewrite forall_lanes_iff in H. specialize (H j Hj). apply andb_true_iff in H.
 destruct H as [_ H]. rewrite HS in H. apply Z.eqb_eq in H. exact H.
Qed.
Lemma ld1_u8_mix_prefix_lane : forall L u R j,
  0 <= j < 8 -> j < Zlength L ->
  n_vld1_u8_mix_rel 0 (some_pre L u) R -> lane j R = w8 (Znth j L 0).
Proof.
 intros L u R j Hj HL H. eapply ld1_u8_mix_some_lane; [exact Hj| |exact H].
 replace (0+j) with j by lia. rewrite (Znth_some_pre L u (Zlength L) j 0) by lia.
 assert (E : j <? Zlength L = true) by (apply Z.ltb_lt; lia). rewrite E. reflexivity.
Qed.
Lemma ld1_u8_mix_prefix_independent : forall L u1 u2 R1 R2 j,
  0 <= j < 8 -> j < Zlength L ->
  n_vld1_u8_mix_rel 0 (some_pre L u1) R1 ->
  n_vld1_u8_mix_rel 0 (some_pre L u2) R2 -> lane j R1 = lane j R2.
Proof. intros. rewrite (ld1_u8_mix_prefix_lane L u1 R1 j) by assumption.
 symmetry. apply (ld1_u8_mix_prefix_lane L u2 R2 j); assumption. Qed.
Lemma ld1_u8_mix_all_some_lane : forall idx L R j,
  0 <= idx -> idx+8 <= Zlength L -> 0 <= j < 8 ->
  n_vld1_u8_mix_rel idx (some_all L) R -> lane j R = w8 (Znth (idx+j) L 0).
Proof.
 intros idx L R j Hi HL Hj H. eapply ld1_u8_mix_some_lane; [exact Hj| |exact H].
 rewrite <- (some_pre_0 L). rewrite (Znth_some_pre L 0 (Zlength L) (idx+j) 0) by lia.
 assert (E : idx+j <? Zlength L = true) by (apply Z.ltb_lt; lia). rewrite E. reflexivity.
Qed.
Lemma ld1_u8_mix_implies_old : forall idx L R,
  0 <= idx -> idx+8 <= Zlength L ->
  n_vld1_u8_mix_rel idx (some_all L) R -> R = n_vld1_u8 (win_get idx 8 L).
Proof.
 intros idx L R Hi HL H. pose proof (ld1_u8_mix_length idx (some_all L) R H) as HR.
 apply list_ext_Znth.
 - rewrite HR. unfold n_vld1_u8, n_vld1_s8, map1. rewrite Zlength_ngen by lia. reflexivity.
 - intros j Hj. rewrite HR in Hj. change (Znth j R 0) with (lane j R).
   rewrite (ld1_u8_mix_all_some_lane idx L R j Hi HL Hj H).
   unfold n_vld1_u8, n_vld1_s8, map1, win_get. rewrite Znth_ngen by lia.
   rewrite Znth_sublist by lia. replace (j+idx) with (idx+j) by lia. reflexivity.
Qed.
Lemma old_implies_ld1_u8_mix : forall idx L,
  0 <= idx -> idx+8 <= Zlength L ->
  n_vld1_u8_mix_rel idx (some_all L) (n_vld1_u8 (win_get idx 8 L)).
Proof.
 intros idx L Hi HL. unfold n_vld1_u8_mix_rel, relb_ld1_u8_mix.
 apply andb_true_iff. split.
 - apply Z.eqb_eq. unfold n_vld1_u8, n_vld1_s8, map1. apply Zlength_ngen. lia.
 - rewrite forall_lanes_iff. intros j Hj. unfold lane, n_vld1_u8, n_vld1_s8, map1, win_get.
   rewrite Znth_ngen by lia. rewrite Znth_sublist by lia.
   replace (j+idx) with (idx+j) by lia.
   rewrite <- (some_pre_0 L). rewrite (Znth_some_pre L 0 (Zlength L) (idx+j) 0) by lia.
   assert (E : idx+j <? Zlength L = true) by (apply Z.ltb_lt; lia). rewrite E.
   pose proof (w8_range (Znth (idx+j) L 0)).
   apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia|apply Z.eqb_eq; reflexivity].
Qed.
(* Any concrete byte completion of the mixed resource gives an allowed register.
   This is a pure relation theorem, not undef-to-full memory conversion. *)
Lemma ld1_u8_mix_completion : forall idx S L,
  0 <= idx -> idx+8 <= Zlength L ->
  (forall j v, 0 <= j < 8 -> Znth (idx+j) S None = Some v -> w8 (Znth (idx+j) L 0) = w8 v) ->
  n_vld1_u8_mix_rel idx S (n_vld1_u8 (win_get idx 8 L)).
Proof.
 intros idx S L Hi HL HC. unfold n_vld1_u8_mix_rel, relb_ld1_u8_mix.
 apply andb_true_iff. split.
 - apply Z.eqb_eq. unfold n_vld1_u8, n_vld1_s8, map1. apply Zlength_ngen. lia.
 - rewrite forall_lanes_iff. intros j Hj. unfold lane, n_vld1_u8, n_vld1_s8, map1, win_get.
   rewrite Znth_ngen by lia. rewrite Znth_sublist by lia. replace (j+idx) with (idx+j) by lia.
   pose proof (w8_range (Znth (idx+j) L 0)).
   apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia|].
   destruct (Znth (idx+j) S None) as [v|] eqn:E; [apply Z.eqb_eq; apply HC; assumption|reflexivity].
Qed.

Definition ld1_u8_mix_witness (idx : Z) (S : list (option Z)) : list Z :=
  ngen 8 (fun j => match Znth (idx+j) S None with Some v => w8 v | None => 0 end).
Lemma ld1_u8_mix_nonempty : forall idx S,
  n_vld1_u8_mix_rel idx S (ld1_u8_mix_witness idx S).
Proof.
 intros idx S. unfold n_vld1_u8_mix_rel, relb_ld1_u8_mix.
 apply andb_true_iff. split.
 - apply Z.eqb_eq. unfold ld1_u8_mix_witness. apply Zlength_ngen. lia.
 - rewrite forall_lanes_iff. intros j Hj. unfold lane, ld1_u8_mix_witness. rewrite Znth_ngen by lia.
   destruct (Znth (idx+j) S None) as [v|].
   + pose proof (w8_range v). apply andb_true_iff. split;
      [apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia|apply Z.eqb_eq; reflexivity].
   + reflexivity.
Qed.

(* Monomorphic ghost constructors avoid polymorphic where-clause inference. *)
Definition u8_some_all (L : list Z) : list (option Z) := some_all L.
Definition u8_some_pre (L : list Z) (u : Z) : list (option Z) := some_pre L u.
