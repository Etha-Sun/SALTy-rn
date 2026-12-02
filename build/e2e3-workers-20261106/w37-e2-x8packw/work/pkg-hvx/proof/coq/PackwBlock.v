(* Block structure of the reference layout [pack_refh]: header, K tile and gap of one 8-row block, as list identities.
   Pure list facts only; shared by every ISA package of x8-packw x8c8. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From VektoRvv Require Import RvvModel.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile.
Local Open Scope Z_scope.
Local Open Scope list.

Section Blk.
Variables (g nc kc extra : Z) (X : list Z) (hb : Z) (Bl O0 : list Z).
Hypothesis Hg : 1 <= g.
Hypothesis Hnc : 1 <= nc.
Hypothesis Hkc : 1 <= kc.
Hypothesis Hex : 0 <= extra.

Let NB := nblk nc.
Let BLK := blk kc extra.
Let PAY := pay kc.

Lemma NB_pos : 1 <= NB.
Proof. unfold NB, nblk. apply Z.div_le_lower_bound; lia. Qed.
Lemma PAY_ge : 32 <= PAY.
Proof. unfold PAY, pay, kbc. pose proof (Z.div_pos (kc + 7) 8 ltac:(lia) ltac:(lia)). lia. Qed.
Lemma BLK_eq : BLK = PAY + extra.
Proof. reflexivity. Qed.

Lemma idx_le : forall gg nb, 0 <= gg < g -> 0 <= nb < NB -> 0 <= gg * NB + nb /\ gg * NB + nb + 1 <= g * NB.
Proof.
  intros gg nb Hgg Hnb. pose proof NB_pos.
  assert (E : (gg + 1) * NB <= g * NB) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E2 : gg * NB >= 0) by (apply Z.le_ge; apply Z.mul_nonneg_nonneg; lia).
  split; lia.
Qed.

Lemma blk_pos : 32 <= BLK.
Proof. rewrite BLK_eq. pose proof PAY_ge. lia. Qed.

Lemma blk_room : forall gg nb, 0 <= gg < g -> 0 <= nb < NB ->
  0 <= (gg * NB + nb) * BLK /\ (gg * NB + nb) * BLK + BLK <= g * NB * BLK.
Proof.
  intros gg nb Hgg Hnb. destruct (idx_le gg nb Hgg Hnb) as [A B]. pose proof blk_pos.
  split.
  - apply Z.mul_nonneg_nonneg; lia.
  - assert (E : (gg * NB + nb + 1) * BLK <= g * NB * BLK) by (apply Z.mul_le_mono_nonneg_r; lia). nia.
Qed.

Lemma ref_len : Zlength (pack_refh g nc kc extra X hb Bl O0) = total g nc kc extra.
Proof.
  unfold pack_refh. apply pack_ref_length. unfold total. fold NB. fold BLK.
  pose proof NB_pos. pose proof blk_pos. pose proof BLK_eq.
  assert (Hgn : 1 <= g * NB) by nia.
  assert (E : 1 * BLK <= g * NB * BLK) by (apply Z.mul_le_mono_nonneg_r; [ lia | exact Hgn ]).
  pose proof PAY_ge. lia.
Qed.

Lemma blk_total : forall gg nb, 0 <= gg < g -> 0 <= nb < NB ->
  (gg * NB + nb) * BLK + PAY <= total g nc kc extra.
Proof.
  intros gg nb Hgg Hnb. destruct (blk_room gg nb Hgg Hnb) as [A B].
  pose proof BLK_eq. unfold total. fold NB. fold BLK. lia.
Qed.

(* the byte at in-block offset [o] of block (gg, nb) *)
Lemma ref_blk_nth : forall gg nb o, 0 <= gg < g -> 0 <= nb < NB -> 0 <= o < BLK ->
  (gg * NB + nb) * BLK + o < total g nc kc extra ->
  Znth ((gg * NB + nb) * BLK + o) (pack_refh g nc kc extra X hb Bl O0) 0 =
  out_byte g nc kc extra X (if hb =? 0 then None else Some Bl) O0 ((gg * NB + nb) * BLK + o).
Proof.
  intros gg nb o Hgg Hnb Ho Hpt. unfold pack_refh, pack_ref.
  pose proof NB_pos. pose proof PAY_ge.
  assert (Hp : 0 <= (gg * NB + nb) * BLK + o < total g nc kc extra).
  { destruct (blk_room gg nb Hgg Hnb) as [A B]. lia. }
  rewrite Znth_zgen by exact Hp. reflexivity.
Qed.

Lemma blk_divs : forall gg nb o, 0 <= gg < g -> 0 <= nb < NB -> 0 <= o < BLK ->
  ((gg * NB + nb) * BLK + o) / BLK = gg * NB + nb /\ ((gg * NB + nb) * BLK + o) mod BLK = o /\
  (gg * NB + nb) / NB = gg /\ (gg * NB + nb) mod NB = nb.
Proof.
  intros gg nb o Hgg Hnb Ho. pose proof NB_pos.
  assert (Hb1 : 1 <= BLK) by (rewrite BLK_eq; pose proof PAY_ge; lia).
  repeat split.
  - symmetry. apply Z.div_unique with (r := o); lia.
  - symmetry. apply Z.mod_unique with (q := gg * NB + nb); lia.
  - symmetry. apply Z.div_unique with (r := nb); lia.
  - symmetry. apply Z.mod_unique with (q := gg); lia.
Qed.

(* header slot *)
Lemma ref_blk_hdr : forall gg nb, 0 <= gg < g -> 0 <= nb < NB -> Zlength O0 = total g nc kc extra ->
  sublist ((gg * NB + nb) * BLK) ((gg * NB + nb) * BLK + 32) (pack_refh g nc kc extra X hb Bl O0) =
  hdr_val hb Bl (gg * nc + nb * 8) (rows_of nc nb) (sublist ((gg * NB + nb) * BLK) ((gg * NB + nb) * BLK + 32) O0).
Proof.
  intros gg nb Hgg Hnb HO. pose proof NB_pos. pose proof PAY_ge.
  pose proof blk_pos as Hb1.
  destruct (blk_room gg nb Hgg Hnb) as [HD0 HD1].
  assert (HT : (gg * NB + nb) * BLK + 32 <= total g nc kc extra).
  { pose proof (blk_total gg nb Hgg Hnb). pose proof PAY_ge. unfold PAY in *. lia. }
  assert (Hh : Zlength (hdr_val hb Bl (gg * nc + nb * 8) (rows_of nc nb) (sublist ((gg * NB + nb) * BLK) ((gg * NB + nb) * BLK + 32) O0)) = 32).
  { unfold hdr_val. destruct (hb =? 0); [ apply Zlength_zeros; lia | apply Zlength_zgen; lia ]. }
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_sublist by (rewrite ref_len; lia).
  rewrite Hh.
  split; [ lia | ].
  intros o Ho. rewrite Znth_sublist by lia.
  replace (o + (gg * NB + nb) * BLK) with ((gg * NB + nb) * BLK + o) by lia.
  rewrite (ref_blk_nth gg nb o) by lia.
  destruct (blk_divs gg nb o Hgg Hnb ltac:(lia)) as (D1 & D2 & D3 & D4).
  unfold out_byte. fold NB. fold BLK. rewrite D1, D2, D3, D4.
  assert (Hlt : o <? 32 = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt. unfold hdr_val.
  destruct (hb =? 0) eqn:Ehb.
  - rewrite Znth_zeros by lia. reflexivity.
  - rewrite Znth_zgen by lia.
    destruct (o / 4 <? rows_of nc nb) eqn:Er.
    + (repeat f_equal); try lia.
    + rewrite Znth_sublist by lia. f_equal. lia.
Qed.

(* K tile *)
Lemma ref_blk_tile : forall gg nb, 0 <= gg < g -> 0 <= nb < NB ->
  sublist ((gg * NB + nb) * BLK + 32) ((gg * NB + nb) * BLK + PAY) (pack_refh g nc kc extra X hb Bl O0) =
  pack_k8 kc X
    ((gg * nc + nb * 8 + Z.min 0 (rows_of nc nb - 1)) * kc) ((gg * nc + nb * 8 + Z.min 1 (rows_of nc nb - 1)) * kc)
    ((gg * nc + nb * 8 + Z.min 2 (rows_of nc nb - 1)) * kc) ((gg * nc + nb * 8 + Z.min 3 (rows_of nc nb - 1)) * kc)
    ((gg * nc + nb * 8 + Z.min 4 (rows_of nc nb - 1)) * kc) ((gg * nc + nb * 8 + Z.min 5 (rows_of nc nb - 1)) * kc)
    ((gg * nc + nb * 8 + Z.min 6 (rows_of nc nb - 1)) * kc) ((gg * nc + nb * 8 + Z.min 7 (rows_of nc nb - 1)) * kc).
Proof.
  intros gg nb Hgg Hnb. pose proof NB_pos. pose proof PAY_ge. pose proof BLK_eq.
  destruct (blk_room gg nb Hgg Hnb) as [HD0 HD1].
  assert (HT : (gg * NB + nb) * BLK + PAY <= total g nc kc extra).
  { exact (blk_total gg nb Hgg Hnb). }
  assert (HKB : PAY = 32 + 64 * kbc kc) by reflexivity.
  assert (Hkb0 : 0 <= kbc kc) by (unfold kbc; apply Z.div_pos; lia).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_sublist by (rewrite ref_len; lia).
  rewrite Zlength_pack_k8 by lia.
  split; [ lia | ].
  intros o Ho. rewrite Znth_sublist by lia.
  replace (o + ((gg * NB + nb) * BLK + 32)) with ((gg * NB + nb) * BLK + (32 + o)) by lia.
  rewrite (ref_blk_nth gg nb (32 + o)) by lia.
  destruct (blk_divs gg nb (32 + o) Hgg Hnb ltac:(lia)) as (D1 & D2 & D3 & D4).
  unfold out_byte. fold NB. fold BLK. rewrite D1, D2, D3, D4.
  assert (Hl1 : 32 + o <? 32 = false) by (apply Z.ltb_ge; lia).
  assert (Hl2 : 32 + o <? pay kc = true) by (apply Z.ltb_lt; lia).
  rewrite Hl1, Hl2.
  unfold pack_k8. rewrite Znth_zgen by lia.
  replace (32 + o - 32) with o by lia.
  destruct (o / 64 * 8 + o mod 8 <? kc) eqn:Ec; [ | reflexivity ].
  unfold wbyte.
  assert (Hr : 0 <= o mod 64 / 8 < 8).
  { pose proof (Z.mod_pos_bound o 64 ltac:(lia)). split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. }
  set (r := o mod 64 / 8) in *.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
  assert (Hz : forall (a0 a1 a2 a3 a4 a5 a6 a7 : Z), 0 <= r < 8 ->
     Znth r (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: nil) 0 =
     if r =? 0 then a0 else if r =? 1 then a1 else if r =? 2 then a2 else if r =? 3 then a3
     else if r =? 4 then a4 else if r =? 5 then a5 else if r =? 6 then a6 else a7).
  { intros. destruct Hcase as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity. }
  rewrite Hz by lia.
  destruct Hcase as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; simpl; f_equal; unfold Znth; nia.
Qed.

(* gap: bytes after the payload are the initial bytes *)
Lemma ref_blk_gap : forall gg nb p, 0 <= gg < g -> 0 <= nb < NB ->
  (gg * NB + nb) * BLK + PAY <= p < Z.min ((gg * NB + nb + 1) * BLK) (total g nc kc extra) ->
  Znth p (pack_refh g nc kc extra X hb Bl O0) 0 = Znth p O0 0.
Proof.
  intros gg nb p Hgg Hnb Hp. pose proof NB_pos. pose proof PAY_ge.
  remember (p - (gg * NB + nb) * BLK) as o.
  assert (Hpo : p = (gg * NB + nb) * BLK + o) by lia.
  assert (Ho : 0 <= o < BLK).
  { assert (Hb : (gg * NB + nb + 1) * BLK = (gg * NB + nb) * BLK + BLK) by ring.
    pose proof (Z.le_min_l ((gg * NB + nb + 1) * BLK) (total g nc kc extra)). lia. }
  subst p. rewrite (ref_blk_nth gg nb o) by lia.
  destruct (blk_divs gg nb o Hgg Hnb Ho) as (D1 & D2 & D3 & D4).
  unfold out_byte. fold NB. fold BLK. rewrite D1, D2, D3, D4.
  assert (Hl1 : o <? 32 = false) by (apply Z.ltb_ge; lia).
  assert (Hl2 : o <? pay kc = false) by (apply Z.ltb_ge; lia).
  rewrite Hl1, Hl2. reflexivity.
Qed.

End Blk.

(* header contents written by copy_bias / zero_bias *)
Lemma hdr_val_zero : forall hb Bl woff n H, hb = 0 -> hdr_val hb Bl woff n H = zeros 32.
Proof. intros. unfold hdr_val. subst. reflexivity. Qed.

Lemma hdr_val_split : forall hb (Bl : list Z) woff n (H : list Z), hb <> 0 -> 0 <= n <= 8 -> 0 <= woff ->
  woff + n <= Zlength Bl -> Zlength H = 32 ->
  hdr_val hb Bl woff n H = bytes_of_words (sublist woff (woff + n) Bl) ++ sublist (4 * n) 32 H.
Proof.
  intros hb Bl woff n H Hhb Hn Hw HB HH.
  assert (Ehb : (hb =? 0) = false) by (apply Z.eqb_neq; exact Hhb).
  unfold hdr_val. rewrite Ehb.
  assert (HWl : Zlength (bytes_of_words (sublist woff (woff + n) Bl)) = 4 * n)
    by (rewrite Zlength_bytes_of_words, Zlength_sublist by lia; lia).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_zgen by lia. rewrite Zlength_app, HWl, Zlength_sublist by lia.
  split; [ lia | ].
  intros o Ho. rewrite Znth_zgen by lia.
  destruct (Z_lt_ge_dec o (4 * n)) as [Hlt | Hge].
  - assert (Hq : o / 4 <? n = true) by (apply Z.ltb_lt; apply Z.div_lt_upper_bound; lia).
    rewrite Hq. rewrite app_Znth1 by lia.
    rewrite bw_nth_j by (rewrite Zlength_sublist by lia; lia).
    assert (Hq2 : 0 <= o / 4 < n) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
    rewrite Znth_sublist by lia.
    f_equal. f_equal. lia.
  - assert (Hq : o / 4 <? n = false) by (apply Z.ltb_ge; apply Z.div_le_lower_bound; lia).
    rewrite Hq. rewrite app_Znth2 by lia. rewrite HWl.
    rewrite Znth_sublist by lia. f_equal. lia.
Qed.
