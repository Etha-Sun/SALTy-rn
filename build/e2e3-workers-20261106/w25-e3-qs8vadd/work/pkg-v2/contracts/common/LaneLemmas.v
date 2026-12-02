(* Round-trip and bound lemmas for the lane/word packing used by the named intrinsic functions. *)
Require Import ZArith List Lia.
Require Import LaneBase.
Import ListNotations.
Open Scope Z_scope.

Lemma uwrap_bounds : forall n x, 0 < n -> 0 <= uwrap n x < 2^n.
Proof. intros. unfold uwrap. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

Lemma swrap_bounds : forall n x, 0 < n -> -(2^(n-1)) <= swrap n x < 2^(n-1).
Proof.
  intros n x H. unfold swrap.
  assert (E : 2^n = 2 * 2^(n-1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (P : 0 < 2^(n-1)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mod_pos_bound (x + 2^(n-1)) (2^n)) as B. assert (0 < 2^n) by lia. specialize (B H0). lia.
Qed.

Lemma swrap_id : forall n x, 0 < n -> -(2^(n-1)) <= x < 2^(n-1) -> swrap n x = x.
Proof.
  intros n x H B. unfold swrap.
  assert (E : 2^n = 2 * 2^(n-1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma uwrap_id : forall n x, 0 <= x < 2^n -> uwrap n x = x.
Proof. intros. unfold uwrap. apply Z.mod_small. lia. Qed.

Lemma swrap_uwrap : forall n x, 0 < n -> swrap n (uwrap n x) = swrap n x.
Proof.
  intros n x H. unfold swrap, uwrap.
  rewrite Zplus_mod, Z.mod_mod by (apply Z.pow_nonzero; lia).
  rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma uwrap_swrap : forall n x, 0 < n -> uwrap n (swrap n x) = uwrap n x.
Proof.
  intros n x H. unfold uwrap, swrap.
  assert (Hn : 2^n <> 0) by (apply Z.pow_nonzero; lia).
  assert (E : 2^n = 2 * 2^(n-1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (P : 0 < 2^(n-1)) by (apply Z.pow_pos_nonneg; lia).
  replace (((x + 2^(n-1)) mod 2^n - 2^(n-1))) with ((x + 2^(n-1)) mod 2^n + (-(2^(n-1)))) by lia.
  rewrite Zplus_mod, Z.mod_mod by exact Hn.
  rewrite <- Zplus_mod.
  replace (x + 2^(n-1) + - 2^(n-1)) with x by lia. reflexivity.
Qed.

Lemma ssat_bounds : forall n x, -(2^(n-1)) <= ssat n x <= 2^(n-1) - 1 \/ 2^(n-1) <= 0.
Proof. intros. unfold ssat. lia. Qed.

Lemma ssat_range : forall n x, 0 < n -> -(2^(n-1)) <= ssat n x < 2^(n-1).
Proof.
  intros n x H. unfold ssat. pose proof (Z.pow_pos_nonneg 2 (n-1) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma swrap_ssat : forall n x, 0 < n -> swrap n (ssat n x) = ssat n x.
Proof. intros n x H. pose proof (ssat_range n x H). apply swrap_id; lia. Qed.

Lemma ssat_id : forall n x, -(2^(n-1)) <= x <= 2^(n-1) - 1 -> ssat n x = x.
Proof. intros. unfold ssat. lia. Qed.

Lemma swrap_swrap_pow : forall n x, 0 < n -> swrap n (swrap n x) = swrap n x.
Proof. intros n x H. pose proof (swrap_bounds n x H). apply swrap_id; lia. Qed.

(* pack/unpack *)
Lemma pack_lanes_bound : forall w l, 0 < w -> Forall (fun x => 0 <= x < 2^w) l -> 0 <= pack_lanes w l < 2^(w * Z.of_nat (length l)).
Proof.
  intros w l Hw. induction l as [|a l IH]; intros F; cbn [pack_lanes length].
  - simpl. lia.
  - inversion F; subst. specialize (IH H2).
    assert (E : 2^(w * Z.of_nat (S (length l))) = 2^w * 2^(w * Z.of_nat (length l))).
    { rewrite <- Z.pow_add_r by (try lia; apply Z.mul_nonneg_nonneg; lia).
      f_equal. rewrite Nat2Z.inj_succ. lia. }
    rewrite (Z.mod_small a) by lia.
    pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
    rewrite E.
    split; [nia|]. nia.
Qed.

Lemma lane_pack : forall w l i, 0 < w -> Forall (fun x => 0 <= x < 2^w) l -> (i < length l)%nat ->
  (pack_lanes w l / 2^(w * Z.of_nat i)) mod 2^w = nth i l 0.
Proof.
  intros w l. induction l as [|a l IH]; intros i Hw F Hi; simpl in *.
  - lia.
  - inversion F; subst.
    assert (Hp : 0 < 2^w) by (apply Z.pow_pos_nonneg; lia).
    rewrite (Z.mod_small a) by lia.
    destruct i as [|j].
    + simpl. rewrite Z.mul_0_r. simpl. rewrite Z.div_1_r. rewrite (Z.mul_comm (2^w)). rewrite Z.mod_add by lia.
      apply Z.mod_small. lia.
    + simpl. rewrite Zpos_P_of_succ_nat. assert (Hj : (j < length l)%nat) by lia.
      replace (w * Z.succ (Z.of_nat j)) with (w + w * Z.of_nat j) by lia.
      rewrite Z.pow_add_r by (try lia; apply Z.mul_nonneg_nonneg; lia).
      assert (Hq : 0 < 2^(w * Z.of_nat j)) by (apply Z.pow_pos_nonneg; try lia; apply Z.mul_nonneg_nonneg; lia).
      rewrite <- Z.div_div by lia.
      replace ((a + 2^w * pack_lanes w l) / 2^w) with (pack_lanes w l).
      * apply IH; auto.
      * rewrite (Z.mul_comm (2^w)), Z.add_comm, Z.div_add_l by lia. rewrite (Z.div_small a) by lia. lia.
Qed.

Lemma map_nth_seq_0 : forall (l : list Z), l = map (fun i => nth i l 0) (seq 0 (length l)).
Proof.
  intros l. induction l as [|a l IH]; simpl; [reflexivity|].
  f_equal. rewrite <- seq_shift, map_map. simpl.
  rewrite IH at 1. reflexivity.
Qed.

Lemma lanes_of_word_pack : forall w l, 0 < w -> Forall (fun x => 0 <= x < 2^w) l ->
  lanes_of_word w (length l) (pack_lanes w l) = l.
Proof.
  intros w l Hw F. unfold lanes_of_word.
  rewrite (map_nth_seq_0 l) at 2.
  apply map_ext_in. intros i Hi. apply in_seq in Hi.
  apply lane_pack; auto. lia.
Qed.

Lemma chunk_ok : forall k fuel (l : list Z), (0 < k)%nat -> (length l <= fuel)%nat -> Nat.divide k (length l) ->
  Forall (fun c : list Z => (length c = k)%nat) (chunk k fuel l) /\ concat (chunk k fuel l) = l.
Proof.
  intros k fuel. induction fuel as [|f IH]; intros l Hk Hl Hd; cbn [chunk].
  - destruct l; [split; constructor | simpl in Hl; lia].
  - destruct l as [|x l'] eqn:E; [split; constructor|].
    rewrite <- E in *.
    assert (Hpos : (0 < length l)%nat) by (rewrite E; simpl; lia).
    assert (Hlen : (k <= length l)%nat) by (apply Nat.divide_pos_le; auto).
    destruct (IH (skipn k l)) as [IH1 IH2].
    + auto.
    + rewrite length_skipn. lia.
    + rewrite length_skipn. apply Nat.divide_sub_r; [exact Hd | apply Nat.divide_refl].
    + split.
      * constructor; [rewrite length_firstn; lia|exact IH1].
      * simpl. rewrite IH2. apply firstn_skipn.
Qed.

Lemma words_lanes_roundtrip : forall w k (l : list Z), 0 < w -> (0 < k)%nat -> Nat.divide k (length l) ->
  Forall (fun x => 0 <= x < 2^w) l ->
  lanes_of_words w k (words_of_lanes w k l) = l.
Proof.
  intros w k l Hw Hk Hd F. unfold words_of_lanes, lanes_of_words.
  destruct (chunk_ok k (length l) l Hk (le_n _) Hd) as [C1 C2].
  rewrite flat_map_concat_map, map_map.
  assert (Hfm : forall cs : list (list Z), Forall (fun c => length c = k /\ Forall (fun x => 0 <= x < 2^w) c) cs ->
            concat (map (fun c => lanes_of_word w k (pack_lanes w c)) cs) = concat cs).
  { induction cs as [|c cs IH]; intros H; simpl; [reflexivity|].
    inversion H; subst. destruct H2 as [Hc Hf].
    rewrite <- Hc at 1. rewrite lanes_of_word_pack by auto. rewrite IH by auto. reflexivity. }
  rewrite Hfm; [exact C2|].
  assert (Hin : forall c, In c (chunk k (length l) l) -> Forall (fun x => 0 <= x < 2^w) c).
  { intros c Hc. rewrite Forall_forall in F |- *. intros x Hx. apply F.
    rewrite <- C2. apply in_concat. exists c. auto. }
  rewrite Forall_forall in C1 |- *. intros c Hc. split; [apply C1; auto | apply Hin; auto].
Qed.

Lemma length_concat_k : forall k (cs : list (list Z)), Forall (fun c : list Z => (length c = k)%nat) cs ->
  length (concat cs) = (length cs * k)%nat.
Proof.
  induction cs as [|c cs IH]; intros F; simpl; [reflexivity|].
  inversion F; subst. rewrite length_app, IH by auto. lia.
Qed.

Lemma length_words_of_lanes : forall w k (l : list Z), (0 < k)%nat -> Nat.divide k (length l) ->
  length (words_of_lanes w k l) = Nat.div (length l) k.
Proof.
  intros w k l Hk Hd. unfold words_of_lanes. rewrite length_map.
  destruct (chunk_ok k (length l) l Hk (le_n _) Hd) as [C1 C2].
  assert (Hl : length l = (length (chunk k (length l) l) * k)%nat).
  { rewrite <- (length_concat_k k _ C1), C2. reflexivity. }
  rewrite Hl at 2. rewrite Nat.div_mul by lia. reflexivity.
Qed.
