From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations.
Local Open Scope Z_scope.

(* Equality of exactly the observable active prefix; inactive lanes are free. *)
Definition prefix_eq (c : Z) (A B : list Z) : Prop :=
  forall j, 0 <= j < c -> lane j A = lane j B.

Lemma prefix_eq_refl : forall c A, prefix_eq c A A.
Proof. unfold prefix_eq; auto. Qed.

Lemma prefix_map2 : forall c f A A' B B',
  0 <= c <= 4 -> prefix_eq c A A' -> prefix_eq c B B' ->
  prefix_eq c (map2 4 f A B) (map2 4 f A' B').
Proof.
  unfold prefix_eq, map2, lane. intros c f A A' B B' Hc HA HB j Hj.
  rewrite !Znth_ngen by lia. rewrite (HA j Hj), (HB j Hj). reflexivity.
Qed.

Lemma prefix_map3 : forall c f A A' B B' C C',
  0 <= c <= 4 -> prefix_eq c A A' -> prefix_eq c B B' -> prefix_eq c C C' ->
  prefix_eq c (map3 4 f A B C) (map3 4 f A' B' C').
Proof.
  unfold prefix_eq, map3, lane. intros c f A A' B B' C C' Hc HA HB HC j Hj.
  rewrite !Znth_ngen by lia. rewrite (HA j Hj), (HB j Hj), (HC j Hj). reflexivity.
Qed.

(* These are the actual unified-library compare and select functions used by A. *)
Definition neon_update (V I X J : list Z) : list Z * list Z :=
  let M := n_vcgtq_f32 X V in
  (n_vbslq_f32 M X V, n_vbslq_u32 M J I).

Lemma neon_update_prefix : forall c V V' I I' X X' J J',
  0 <= c <= 4 -> prefix_eq c V V' -> prefix_eq c I I' ->
  prefix_eq c X X' -> prefix_eq c J J' ->
  prefix_eq c (fst (neon_update V I X J)) (fst (neon_update V' I' X' J')) /\
  prefix_eq c (snd (neon_update V I X J)) (snd (neon_update V' I' X' J')).
Proof.
  intros c V V' I I' X X' J J' Hc HV HI HX HJ.
  assert (HM : prefix_eq c (n_vcgtq_f32 X V) (n_vcgtq_f32 X' V')).
  { apply prefix_map2; assumption. }
  unfold neon_update; simpl; split; apply prefix_map3; assumption.
Qed.

Fixpoint neon_updates (xs : list (list Z * list Z)) (state : list Z * list Z)
  : list Z * list Z :=
  match xs with
  | [] => state
  | (X,J) :: rest => neon_updates rest (neon_update (fst state) (snd state) X J)
  end.

Lemma neon_updates_prefix : forall xs ys c V V' I I',
  0 <= c <= 4 ->
  Forall2 (fun x y => prefix_eq c (fst x) (fst y) /\ prefix_eq c (snd x) (snd y)) xs ys ->
  prefix_eq c V V' -> prefix_eq c I I' ->
  prefix_eq c (fst (neon_updates xs (V,I))) (fst (neon_updates ys (V',I'))) /\
  prefix_eq c (snd (neon_updates xs (V,I))) (snd (neon_updates ys (V',I'))).
Proof.
  intros xs ys c V V' I I' Hc H.
  revert V V' I I'. induction H as [|[X J] [Y K] xs ys [HX HJ] Hrest IH];
    intros V V' I I' HV HI; simpl in *.
  - split; assumption.
  - destruct (neon_update_prefix c V V' I I' X Y J K Hc HV HI HX HJ) as [HVn HIn].
    destruct (neon_update V I X J), (neon_update V' I' Y K); simpl in *.
    apply IH; assumption.
Qed.

Lemma partial_float_load_active : forall idx c L R j,
  0 <= j < 4 -> idx + j < c -> n_vld1q_f32_part_rel idx c L R ->
  lane j R = bits32 (Znth (idx+j) L (of32 0)).
Proof.
  intros idx c L R j Hj Hjc H.
  unfold n_vld1q_f32_part_rel, relb_ld1q_part in H.
  apply andb_true_iff in H. destruct H as [_ H].
  rewrite forall_lanes_iff in H. specialize (H j Hj).
  apply andb_true_iff in H. destruct H as [_ H].
  assert (E : idx+j <? c = true) by (apply Z.ltb_lt; lia).
  rewrite E in H. now apply Z.eqb_eq in H.
Qed.
Lemma partial_index_load_active : forall idx c L R j,
  0 <= j < 4 -> idx + j < c -> n_vld1q_u32_part_rel idx c L R ->
  lane j R = w32 (Znth (idx+j) L 0).
Proof.
  intros idx c L R j Hj Hjc H.
  unfold n_vld1q_u32_part_rel, relb_ld1q_u32_part in H.
  apply andb_true_iff in H. destruct H as [_ H].
  rewrite forall_lanes_iff in H. specialize (H j Hj).
  apply andb_true_iff in H. destruct H as [_ H].
  assert (E : idx+j <? c = true) by (apply Z.ltb_lt; lia).
  rewrite E in H. now apply Z.eqb_eq in H.
Qed.
Lemma partial_float_load_prefix : forall c L R S,
  0 <= c <= 4 -> n_vld1q_f32_part_rel 0 c L R -> n_vld1q_f32_part_rel 0 c L S ->
  prefix_eq c R S.
Proof.
  intros c L R S Hc HR HS j Hj.
  rewrite (partial_float_load_active 0 c L R j) by (try assumption; lia).
  rewrite (partial_float_load_active 0 c L S j) by (try assumption; lia). reflexivity.
Qed.
Lemma partial_index_load_prefix : forall c L R S,
  0 <= c <= 4 -> n_vld1q_u32_part_rel 0 c L R -> n_vld1q_u32_part_rel 0 c L S ->
  prefix_eq c R S.
Proof.
  intros c L R S Hc HR HS j Hj.
  rewrite (partial_index_load_active 0 c L R j) by (try assumption; lia).
  rewrite (partial_index_load_active 0 c L S j) by (try assumption; lia). reflexivity.
Qed.

(* The tail extracts low lanes, and optionally high lanes before its final lane
   store. These lemmas cover precisely the values observed for c = 1, 2, 3. *)
Lemma low_lane : forall V j, 0 <= j < 2 -> lane j (n_vget_low_f32 V) = lane j V.
Proof. intros; unfold lane, n_vget_low_f32; rewrite Znth_ngen by lia; reflexivity. Qed.
Lemma high_lane : forall V j, 0 <= j < 2 -> lane j (n_vget_high_f32 V) = lane (j+2) V.
Proof. intros; unfold lane, n_vget_high_f32; rewrite Znth_ngen by lia; reflexivity. Qed.

Definition tail_float_values (c : Z) (V : list Z) : list fp32 :=
  if c =? 1 then n_vst1_lane_f32 (n_vget_low_f32 V) 0
  else if c =? 2 then n_vst1_f32 (n_vget_low_f32 V)
  else n_vst1_f32 (n_vget_low_f32 V) ++ n_vst1_lane_f32 (n_vget_high_f32 V) 0.

Lemma tail_float_observation : forall c V W,
  1 <= c <= 3 -> prefix_eq c V W -> tail_float_values c V = tail_float_values c W.
Proof.
  intros c V W Hc H.
  assert (H0 : lane 0 V = lane 0 W) by (apply H; lia).
  destruct (Z.eq_dec c 1) as [E1|H1].
  - subst c. change ([of32 (lane 0 V)] = [of32 (lane 0 W)]). now rewrite H0.
  - assert (Hone : lane 1 V = lane 1 W) by (apply H; lia).
    assert (H2 : c = 2 \/ c = 3) by lia.
    destruct H2 as [E2|E3]; subst c.
    + change ([of32 (lane 0 V); of32 (lane 1 V)] = [of32 (lane 0 W); of32 (lane 1 W)]).
      now rewrite H0, Hone.
    + assert (Htwo : lane 2 V = lane 2 W) by (apply H; lia).
      change ([of32 (lane 0 V); of32 (lane 1 V); of32 (lane 2 V)] =
              [of32 (lane 0 W); of32 (lane 1 W); of32 (lane 2 W)]).
      now rewrite H0, Hone, Htwo.
Qed.

(* Current v1.5 contract: every active cell is Some, with arbitrary holes elsewhere. *)
Lemma mixed_float_load_prefix : forall c S R T,
  0 <= c <= 4 -> (forall j, 0 <= j < c -> exists v, Znth j S None = Some v) ->
  n_vld1q_f32_mix_rel 0 S R -> n_vld1q_f32_mix_rel 0 S T -> prefix_eq c R T.
Proof.
  intros c S R T Hc HS HR HT j Hj. destruct (HS j Hj) as [v Hv].
  replace j with (0+j) in Hv by lia.
  rewrite (ld1q_f32_mix_lane 0 S R j v) by (try assumption; lia).
  rewrite (ld1q_f32_mix_lane 0 S T j v) by (try assumption; lia). reflexivity.
Qed.
Lemma mixed_index_load_prefix : forall c S R T,
  0 <= c <= 4 -> (forall j, 0 <= j < c -> exists v, Znth j S None = Some v) ->
  n_vld1q_u32_mix_rel 0 S R -> n_vld1q_u32_mix_rel 0 S T -> prefix_eq c R T.
Proof.
  intros c S R T Hc HS HR HT j Hj. destruct (HS j Hj) as [v Hv].
  replace j with (0+j) in Hv by lia.
  rewrite (ld1q_u32_mix_lane 0 S R j v) by (try assumption; lia).
  rewrite (ld1q_u32_mix_lane 0 S T j v) by (try assumption; lia). reflexivity.
Qed.

Print Assumptions neon_update_prefix.
Print Assumptions neon_updates_prefix.
Print Assumptions partial_float_load_prefix.
Print Assumptions partial_index_load_prefix.
Print Assumptions tail_float_observation.
Print Assumptions mixed_float_load_prefix.
Print Assumptions mixed_index_load_prefix.
