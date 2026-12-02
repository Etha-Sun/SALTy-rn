(* Byte-level lemmas for the AVX2 model, the 16-stage chain W16, chunk lemmas and the tail lemma. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From AvxL Require Import AvxModel.
Require AvxP.Avx2LutCore.
From AvxP Require Import LutAvx.
From LutSpec Require Import LutSpec.
Import ListNotations.
Open Scope Z_scope.

Ltac cpow := repeat match goal with |- context [2 ^ (?a * ?b)] =>
  let v := eval cbv in (2 ^ (a * b)) in change (2 ^ (a * b)) with v end.

Ltac zlia := Z.to_euclidean_division_equations; lia.

Definition byte (v : Z) : Prop := 0 <= v < 256.
Definition word (w : Z) : Prop := 0 <= w < 2^64.

(* ---------- 1. range / byte lemmas ---------- *)

Lemma wb_range : forall w i, byte (wb w i).
Proof. intros. unfold byte, wb. apply Z.mod_pos_bound. lia. Qed.

Lemma pack8_word : forall f, (forall i, 0 <= i < 8 -> byte (f i)) -> word (pack8 f).
Proof.
  intros f H. unfold word, pack8.
  assert (H0 := H 0 ltac:(lia)); assert (H1 := H 1 ltac:(lia)); assert (H2 := H 2 ltac:(lia));
  assert (H3 := H 3 ltac:(lia)); assert (H4 := H 4 ltac:(lia)); assert (H5 := H 5 ltac:(lia));
  assert (H6 := H 6 ltac:(lia)); assert (H7 := H 7 ltac:(lia)).
  unfold byte in *. change (2^64) with 18446744073709551616.
  change (2^8) with 256; change (2^16) with 65536; change (2^24) with 16777216;
  change (2^32) with 4294967296; change (2^40) with 1099511627776;
  change (2^48) with 281474976710656; change (2^56) with 72057594037927936.
  lia.
Qed.

Lemma wb_succ : forall w i, 0 <= i -> wb w (i + 1) = wb (w / 256) i.
Proof.
  intros w i Hi. unfold wb.
  replace (8 * (i + 1)) with (8 + 8 * i) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite <- Z.div_div by (try apply Z.pow_pos_nonneg; lia).
  reflexivity.
Qed.

Lemma wb_zero : forall w, wb w 0 = w mod 256.
Proof. intros. unfold wb. rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r. reflexivity. Qed.

Lemma wb_1 : forall w, wb w 1 = (w / 256) mod 256.
Proof. intros. rewrite <- wb_zero. exact (wb_succ w 0 ltac:(lia)). Qed.

Lemma wb_2 : forall w, wb w 2 = (w/256/256) mod 256.
Proof. intros. exact (eq_trans (wb_succ w 1 ltac:(lia)) (wb_1 (w / 256))). Qed.

Lemma wb_3 : forall w, wb w 3 = (w/256/256/256) mod 256.
Proof. intros. exact (eq_trans (wb_succ w 2 ltac:(lia)) (wb_2 (w / 256))). Qed.

Lemma wb_4 : forall w, wb w 4 = (w/256/256/256/256) mod 256.
Proof. intros. exact (eq_trans (wb_succ w 3 ltac:(lia)) (wb_3 (w / 256))). Qed.

Lemma wb_5 : forall w, wb w 5 = (w/256/256/256/256/256) mod 256.
Proof. intros. exact (eq_trans (wb_succ w 4 ltac:(lia)) (wb_4 (w / 256))). Qed.

Lemma wb_6 : forall w, wb w 6 = (w/256/256/256/256/256/256) mod 256.
Proof. intros. exact (eq_trans (wb_succ w 5 ltac:(lia)) (wb_5 (w / 256))). Qed.

Lemma wb_7 : forall w, wb w 7 = (w/256/256/256/256/256/256/256) mod 256.
Proof. intros. exact (eq_trans (wb_succ w 6 ltac:(lia)) (wb_6 (w / 256))). Qed.

Lemma wb_hi : forall a x i, byte a -> 1 <= i -> wb (a + 256 * x) i = wb x (i - 1).
Proof.
  intros a x i Ha Hi. unfold byte in Ha.
  replace i with ((i - 1) + 1) at 1 by lia.
  rewrite wb_succ by lia.
  replace ((a + 256 * x) / 256) with x by zlia. reflexivity.
Qed.

Lemma wb_lo : forall a x, byte a -> wb (a + 256 * x) 0 = a.
Proof. intros a x Ha. unfold byte in Ha. rewrite wb_zero. zlia. Qed.

Lemma wb_byte0 : forall a, byte a -> wb a 0 = a.
Proof. intros a Ha. unfold byte in Ha. rewrite wb_zero. zlia. Qed.

Lemma pack8_nest : forall f, pack8 f =
  f 0 + 256 * (f 1 + 256 * (f 2 + 256 * (f 3 + 256 * (f 4 + 256 * (f 5 + 256 * (f 6 + 256 * f 7)))))).
Proof. intros. unfold pack8. ring. Qed.

Lemma wb_pack8 : forall f i, (forall j, 0 <= j < 8 -> byte (f j)) -> 0 <= i < 8 -> wb (pack8 f) i = f i.
Proof.
  intros f i H Hi.
  assert (H0 := H 0 ltac:(lia)); assert (H1 := H 1 ltac:(lia)); assert (H2 := H 2 ltac:(lia));
  assert (H3 := H 3 ltac:(lia)); assert (H4 := H 4 ltac:(lia)); assert (H5 := H 5 ltac:(lia));
  assert (H6 := H 6 ltac:(lia)); assert (H7 := H 7 ltac:(lia)).
  rewrite pack8_nest.
  assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) as Hc by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst i;
  repeat (first [ rewrite wb_lo by assumption | rewrite wb_byte0 by assumption
                | rewrite wb_hi by (try assumption; lia); simpl Z.sub ]); reflexivity.
Qed.

Lemma pack8_wb : forall w, word w -> pack8 (wb w) = w.
Proof.
  intros w Hw. unfold word in Hw.
  unfold pack8.
  rewrite wb_zero, wb_1, wb_2, wb_3, wb_4, wb_5, wb_6, wb_7.
  change (2^8) with 256; change (2^16) with 65536; change (2^24) with 16777216;
  change (2^32) with 4294967296; change (2^40) with 1099511627776;
  change (2^48) with 281474976710656; change (2^56) with 72057594037927936.
  change (2^64) with 18446744073709551616 in Hw.
  zlia.
Qed.

Lemma pow_pos2 : forall n, 0 <= n -> 1 <= 2 ^ n.
Proof. intros. pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) H). lia. Qed.

Lemma wb_shift : forall w k i, 0 <= k -> 0 <= i -> wb (w / 2 ^ (8 * k)) i = wb w (i + k).
Proof.
  intros w k i Hk Hi. unfold wb.
  pose proof (pow_pos2 (8 * k) ltac:(lia)); pose proof (pow_pos2 (8 * i) ltac:(lia)).
  rewrite Z.div_div by lia.
  rewrite <- Z.pow_add_r by lia.
  f_equal. f_equal. f_equal. lia.
Qed.

Lemma wb_high : forall w j, word w -> 8 <= j -> wb w j = 0.
Proof.
  intros w j Hw Hj. unfold wb. unfold word in Hw.
  assert (2 ^ 64 <= 2 ^ (8 * j)) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma wb_bits : forall w i, 0 <= i -> wb w i = Z.land (Z.shiftr w (8 * i)) (Z.ones 8).
Proof.
  intros. unfold wb. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma wb_xor : forall a b i, 0 <= i -> wb (av_xor a b) i = Z.lxor (wb a i) (wb b i).
Proof.
  intros a b i Hi. unfold av_xor. rewrite !wb_bits by lia. rewrite Z.shiftr_lxor.
  apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec.
  destruct (Z.testbit (Z.shiftr a (8 * i)) n), (Z.testbit (Z.shiftr b (8 * i)) n),
           (Z.testbit (Z.ones 8) n); reflexivity.
Qed.

Lemma log2_lt64 : forall a, word a -> Z.log2 a < 64.
Proof.
  intros a Ha. destruct (Z.eq_dec a 0) as [E | E].
  - subst a. reflexivity.
  - unfold word in Ha. apply Z.log2_lt_pow2; lia.
Qed.

Lemma lxor_word : forall a b, word a -> word b -> word (Z.lxor a b).
Proof.
  intros a b Ha Hb.
  pose proof (Z.pow_pos_nonneg 2 64 ltac:(lia) ltac:(lia)) as Hp.
  assert (0 <= Z.lxor a b) by (apply Z.lxor_nonneg; unfold word in *; lia).
  unfold word. split; [ assumption | ].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E | E]; [ rewrite E; lia | ].
  apply Z.log2_lt_pow2; [ lia | ].
  pose proof (Z.log2_lxor a b ltac:(unfold word in Ha; lia) ltac:(unfold word in Hb; lia)).
  pose proof (log2_lt64 a Ha). pose proof (log2_lt64 b Hb).
  lia.
Qed.

Lemma word_xor : forall a b, word a -> word b -> word (av_xor a b).
Proof. intros. unfold av_xor. apply lxor_word; assumption. Qed.

Lemma byte_mod256 : forall x, byte (x mod 256).
Proof. intros. unfold byte. apply Z.mod_pos_bound. lia. Qed.

Lemma wb_sub8 : forall a b i, 0 <= i < 8 -> wb (av_sub8 a b) i = (wb a i - wb b i) mod 256.
Proof.
  intros a b i Hi. unfold av_sub8. rewrite wb_pack8; [ reflexivity | | assumption ].
  intros. apply byte_mod256.
Qed.

Lemma wb_subs8 : forall a b i, 0 <= i < 8 -> wb (av_subs8 a b) i = subs8 (wb a i) (wb b i).
Proof.
  intros a b i Hi. unfold av_subs8. rewrite wb_pack8; [ reflexivity | | assumption ].
  intros. unfold subs8. apply byte_mod256.
Qed.

Lemma byte_pshufb_tbl : forall lo hi k, byte (pshufb_tbl lo hi k).
Proof. intros. unfold pshufb_tbl. destruct (k <? 8); apply wb_range. Qed.

Lemma wb_pshufb : forall lo hi b i, 0 <= i < 8 ->
  wb (av_pshufb lo hi b) i = (if wb b i >=? 128 then 0 else pshufb_tbl lo hi (wb b i mod 16)).
Proof.
  intros lo hi b i Hi. unfold av_pshufb. rewrite wb_pack8; [ reflexivity | | assumption ].
  intros j Hj. cbv beta. destruct (wb b j >=? 128).
  - unfold byte; lia.
  - apply byte_pshufb_tbl.
Qed.

Lemma word_sub8 : forall a b, word (av_sub8 a b).
Proof. intros. unfold av_sub8. apply pack8_word. intros. apply byte_mod256. Qed.

Lemma word_subs8 : forall a b, word (av_subs8 a b).
Proof. intros. unfold av_subs8. apply pack8_word. intros. unfold subs8. apply byte_mod256. Qed.

Lemma word_set1_8 : forall v, word (av_set1_8 v).
Proof. intros. unfold av_set1_8. apply pack8_word. intros. apply byte_mod256. Qed.

Lemma word_pshufb : forall lo hi b, word (av_pshufb lo hi b).
Proof.
  intros. unfold av_pshufb. apply pack8_word. intros j Hj. cbv beta.
  destruct (wb b j >=? 128).
  - unfold byte; lia.
  - apply byte_pshufb_tbl.
Qed.

Lemma word_srli64 : forall a n, word a -> 0 <= n -> word (av_srli64 a n).
Proof.
  intros a n Ha Hn. unfold word in *. unfold av_srli64.
  pose proof (pow_pos2 n Hn).
  split.
  - apply Z.div_pos; lia.
  - apply Z.le_lt_trans with a; [ | lia ].
    apply Z.div_le_upper_bound; [ lia | nia ].
Qed.

Lemma word_srli32x2 : forall a n, word a -> 0 <= n -> word (av_srli32x2 a n).
Proof.
  intros a n Ha Hn. unfold word in *. unfold av_srli32x2.
  pose proof (pow_pos2 n Hn).
  change (2 ^ 64) with 18446744073709551616 in Ha.
  change (2 ^ 32) with 4294967296.
  change (2 ^ 64) with 18446744073709551616.
  set (p := 2 ^ n) in *.
  assert (Hlo : 0 <= a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  assert (Hhi : 0 <= a / 4294967296 < 4294967296) by zlia.
  assert (H1 : 0 <= a mod 4294967296 / p <= a mod 4294967296).
  { split; [ apply Z.div_pos; lia | apply Z.div_le_upper_bound; [ lia | nia ] ]. }
  assert (H2 : 0 <= a / 4294967296 / p <= a / 4294967296).
  { split; [ apply Z.div_pos; lia | apply Z.div_le_upper_bound; [ lia | nia ] ]. }
  generalize (a mod 4294967296 / p) (a / 4294967296 / p) H1 H2. intros x y Hx Hy.
  lia.
Qed.

Lemma byte_ext8 : forall lo hi imm, byte (av_ext8 lo hi imm).
Proof. intros. unfold av_ext8. destruct (imm <? 8); apply wb_range. Qed.

Lemma Forall_byte_Znth : forall L i, Forall byte L -> 0 <= i < Zlength L -> byte (Znth i L 0).
Proof.
  intros L i H Hi. unfold Znth. rewrite Forall_forall in H. apply H.
  apply nth_In. rewrite Zlength_correct in Hi. lia.
Qed.

Lemma av_ldw_bytes : forall L i k, Forall byte L -> 0 <= i -> i + 8 <= Zlength L -> 0 <= k < 8 ->
  wb (av_ldw L i) k = Znth (i + k) L 0.
Proof.
  intros L i k HL Hi Hlen Hk. unfold av_ldw. rewrite wb_pack8; [ reflexivity | | assumption ].
  intros j Hj. apply Forall_byte_Znth; [ assumption | lia ].
Qed.

Lemma word_ldw : forall L i, Forall byte L -> 0 <= i -> i + 8 <= Zlength L -> word (av_ldw L i).
Proof.
  intros L i HL Hi Hlen. unfold av_ldw. apply pack8_word.
  intros j Hj. apply Forall_byte_Znth; [ assumption | lia ].
Qed.

Lemma pack8_ext : forall f g, (forall k, 0 <= k < 8 -> f k = g k) -> pack8 f = pack8 g.
Proof.
  intros f g H. unfold pack8.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)), (H 2 ltac:(lia)), (H 3 ltac:(lia)),
          (H 4 ltac:(lia)), (H 5 ltac:(lia)), (H 6 ltac:(lia)), (H 7 ltac:(lia)).
  reflexivity.
Qed.

Lemma av_ldw_sublist : forall L a b i, 0 <= a -> 0 <= i -> a + i + 8 <= b -> b <= Zlength L ->
  av_ldw (sublist a b L) i = av_ldw L (a + i).
Proof.
  intros L a b i Ha Hi Hb HL. unfold av_ldw. apply pack8_ext. intros k Hk.
  rewrite Znth_sublist by lia.
  f_equal. lia.
Qed.

(* ---------- 2. table words ---------- *)

Ltac cong := first [ reflexivity | match goal with
  | |- Z.lxor _ _ = Z.lxor _ _ => f_equal; cong
  | |- Znth _ _ _ = Znth _ _ _ => f_equal; lia end ].

Definition TT (TB : list Z) : Z -> Z := fun a => Znth a TB 0.

Definition vlo (T : Z -> Z) (j lo : Z) : Z :=
  if j <? 1 then AvxP.Avx2LutCore.vt T 0 lo
  else Z.lxor (AvxP.Avx2LutCore.vt T (j - 1) lo) (AvxP.Avx2LutCore.vt T j lo).

Lemma cases16 : forall j, 0 <= j < 16 -> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/
  j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15.
Proof. intros. lia. Qed.

Lemma vtab_gen : forall T j lo, 0 <= j < 16 ->
  AvxP.Avx2LutCore.vtab T j lo =
  if j <? 8 then vlo T j lo
  else Z.lxor (Z.lxor (AvxP.Avx2LutCore.vt T (j - 1) lo) (AvxP.Avx2LutCore.vt T j lo)) (vlo T (j - 8) lo).
Proof.
  intros T j lo Hj. destruct (cases16 j Hj) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]];
    subst j; reflexivity.
Qed.

Lemma tw_lo_bytes : forall TB j h i, Zlength TB = 256 -> Forall byte TB -> 0 <= j < 8 -> 0 <= h <= 1 -> 0 <= i < 8 ->
  wb (tw_lo TB j h) i = vlo (TT TB) j (8 * h + i).
Proof.
  intros TB j h i HL HF Hj Hh Hi. unfold tw_lo, vlo.
  destruct (j <? 1) eqn:E.
  - rewrite av_ldw_bytes by (first [ assumption | lia ]). unfold AvxP.Avx2LutCore.vt, TT. cong.
  - rewrite wb_xor by lia. rewrite !av_ldw_bytes by (first [ assumption | lia ]).
    unfold AvxP.Avx2LutCore.vt, TT.
    cong.
Qed.

Lemma tw_bytes : forall TB j h i, Zlength TB = 256 -> Forall byte TB -> 0 <= j < 16 -> (h = 0 \/ h = 1) -> 0 <= i < 8 ->
  wb (tw TB j h) i = AvxP.Avx2LutCore.vtab (TT TB) j (8 * h + i).
Proof.
  intros TB j h i HL HF Hj Hh Hi.
  assert (Hh' : 0 <= h <= 1) by lia.
  rewrite vtab_gen by lia. unfold tw.
  destruct (j <? 8) eqn:E.
  - apply tw_lo_bytes; auto; lia.
  - rewrite !wb_xor by lia. rewrite !av_ldw_bytes by (first [ assumption | lia ]).
    rewrite tw_lo_bytes by (auto; lia).
    unfold AvxP.Avx2LutCore.vt, TT. cong.
Qed.

(* ---------- 3. the 16-stage chain ---------- *)

Lemma wb_off8 : forall i, 0 <= i < 8 -> wb off8 i = 16.
Proof.
  intros i Hi. unfold off8, av_set1_8. rewrite wb_pack8; [ reflexivity | | assumption ].
  intros. apply byte_mod256.
Qed.

Lemma pshufb_tw : forall TB k y i, Zlength TB = 256 -> Forall byte TB -> 0 <= k < 16 -> 0 <= i < 8 ->
  wb (av_pshufb (tw TB k 0) (tw TB k 1) y) i =
  AvxP.Avx2LutCore.pshufb_byte (AvxP.Avx2LutCore.vtab (TT TB) k) (wb y i).
Proof.
  intros TB k y i HL HF Hk Hi. rewrite wb_pshufb by assumption.
  unfold AvxP.Avx2LutCore.pshufb_byte.
  destruct (wb y i >=? 128) eqn:E; [ reflexivity | ].
  unfold pshufb_tbl.
  assert (Hm : 0 <= wb y i mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  destruct (wb y i mod 16 <? 8) eqn:E2.
  - rewrite tw_bytes by (auto; lia). f_equal; try lia.
  - rewrite tw_bytes by (auto; lia). f_equal; try lia.
Qed.

Lemma wst_word : forall TB n k x acc, word x -> word acc -> word (wst TB n k x acc).
Proof.
  intros TB n. induction n as [|n IH]; intros k x acc Hx Ha; simpl.
  - assumption.
  - apply IH.
    + destruct (k <=? 8); [ apply word_sub8 | apply word_subs8 ].
    + apply word_xor; [ assumption | apply word_pshufb ].
Qed.

Lemma wb_stage_x : forall x k i, 0 <= i < 8 ->
  wb (if k <=? 8 then av_sub8 x off8 else av_subs8 x off8) i =
  (if k <=? 8 then AvxP.Avx2LutCore.sub8 (wb x i) 16 else AvxP.Avx2LutCore.subs8 (wb x i) 16).
Proof.
  intros x k i Hi. destruct (k <=? 8).
  - rewrite wb_sub8 by assumption. rewrite wb_off8 by assumption. reflexivity.
  - rewrite wb_subs8 by assumption. rewrite wb_off8 by assumption. reflexivity.
Qed.

Lemma wst_bytes : forall TB n k x acc i, Zlength TB = 256 -> Forall byte TB -> 1 <= k -> k + Z.of_nat n <= 16 ->
  word x -> word acc -> 0 <= i < 8 ->
  wb (wst TB n k x acc) i = AvxP.Avx2LutCore.stages (TT TB) n k (wb x i) (wb acc i).
Proof.
  intros TB n. induction n as [|n IH]; intros k x acc i HL HF Hk Hkn Hx Ha Hi; simpl.
  - reflexivity.
  - rewrite Nat2Z.inj_succ in Hkn.
    assert (Hx' : word (if k <=? 8 then av_sub8 x off8 else av_subs8 x off8))
      by (destruct (k <=? 8); [ apply word_sub8 | apply word_subs8 ]).
    rewrite IH by (first [ assumption | lia | (apply word_xor; [ assumption | apply word_pshufb ]) ]).
    rewrite wb_xor by lia.
    rewrite pshufb_tw by (try assumption; lia).
    rewrite wb_stage_x by assumption.
    reflexivity.
Qed.

Lemma W16_word : forall TB x, word x -> word (W16 TB x).
Proof.
  intros TB x Hx. unfold W16. apply wst_word; [ assumption | apply word_pshufb ].
Qed.

Lemma lane_bridge : forall T y, AvxP.Avx2LutCore.avx2_lane T y =
  AvxP.Avx2LutCore.stages T 15 1 y (AvxP.Avx2LutCore.pshufb_byte (AvxP.Avx2LutCore.vtab T 0) y).
Proof. intros. reflexivity. Qed.

Lemma W16_bytes : forall TB x i, Zlength TB = 256 -> Forall byte TB -> word x -> 0 <= i < 8 ->
  wb (W16 TB x) i = Znth (wb x i) TB 0.
Proof.
  intros TB x i HL HF Hx Hi. unfold W16.
  rewrite wst_bytes by (first [ assumption | lia | apply word_pshufb ]).
  rewrite pshufb_tw by (try assumption; lia).
  assert (Hb : 0 <= wb x i < 256) by (pose proof (wb_range x i); unfold byte in *; lia).
  pose proof (AvxP.Avx2LutCore.avx2_lane_correct (TT TB) (wb x i) Hb) as Hl.
  rewrite lane_bridge in Hl.
  exact Hl.
Qed.

(* ---------- 4. chunk lemmas ---------- *)

Lemma Zlength_av_bytes : forall w, Zlength (av_bytes w) = 8.
Proof. intros. unfold av_bytes. rewrite Zlength_correct, length_map. reflexivity. Qed.

Lemma Znth_av_bytes : forall w k, 0 <= k < 8 -> Znth k (av_bytes w) 0 = wb w k.
Proof.
  intros w k Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as Hc by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst k; reflexivity.
Qed.

Lemma av_bytes_W16 : forall TB x, Zlength TB = 256 -> Forall byte TB -> word x ->
  av_bytes (W16 TB x) = lut_list TB (av_bytes x).
Proof.
  intros TB x HL HF Hx. unfold av_bytes, lut_list. rewrite map_map.
  apply map_ext_in. intros i Hi. simpl in Hi.
  apply W16_bytes; try assumption. lia.
Qed.

Lemma av_bytes_ldw : forall L i, Forall byte L -> 0 <= i -> i + 8 <= Zlength L ->
  av_bytes (av_ldw L i) = sublist i (i + 8) L.
Proof.
  intros L i HF Hi Hlen.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_av_bytes, Zlength_sublist by lia. lia.
  - intros k Hk. rewrite Zlength_av_bytes in Hk.
    rewrite Znth_av_bytes by lia. rewrite av_ldw_bytes by (first [ assumption | lia ]).
    rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma av_w2_app : forall x0 x1, av_w2 x0 x1 = av_bytes x0 ++ av_bytes x1.
Proof. intros. unfold av_w2, av_wbytes. cbn [flat_map]. rewrite ?app_nil_r. reflexivity. Qed.

Lemma av_w4_app : forall x0 x1 x2 x3, av_w4 x0 x1 x2 x3 = av_bytes x0 ++ av_bytes x1 ++ av_bytes x2 ++ av_bytes x3.
Proof. intros. unfold av_w4, av_wbytes. cbn [flat_map]. rewrite ?app_nil_r. reflexivity. Qed.

Lemma chunk16 : forall TB L, Forall byte L -> Forall byte TB -> Zlength TB = 256 -> Zlength L = 16 ->
  av_w2 (W16 TB (av_ldw L 0)) (W16 TB (av_ldw L 8)) = lut_list TB L.
Proof.
  intros TB L HL HT HTL HLen.
  rewrite av_w2_app.
  rewrite !av_bytes_W16 by (try assumption; apply word_ldw; first [ assumption | lia ]).
  rewrite !av_bytes_ldw by (first [ assumption | lia ]).
  rewrite <- lut_list_app.
  rewrite <- sublist_split by lia.
  rewrite sublist_self by lia. reflexivity.
Qed.

Lemma chunk32 : forall TB L, Forall byte L -> Forall byte TB -> Zlength TB = 256 -> Zlength L = 32 ->
  av_w4 (W16 TB (av_ldw L 0)) (W16 TB (av_ldw L 8)) (W16 TB (av_ldw L 16)) (W16 TB (av_ldw L 24)) = lut_list TB L.
Proof.
  intros TB L HL HT HTL HLen.
  rewrite av_w4_app.
  rewrite !av_bytes_W16 by (try assumption; apply word_ldw; first [ assumption | lia ]).
  rewrite !av_bytes_ldw by (first [ assumption | lia ]).
  rewrite <- !lut_list_app.
  replace (0 + 8) with 8 by lia. replace (8 + 8) with 16 by lia.
  replace (16 + 8) with 24 by lia. replace (24 + 8) with 32 by lia.
  rewrite <- (sublist_split 16 32 24) by lia.
  rewrite <- (sublist_split 8 32 16) by lia.
  rewrite <- (sublist_split 0 32 8) by lia.
  rewrite sublist_self by lia. reflexivity.
Qed.

(* ---------- 5. tail ---------- *)

Lemma word_srli64_32 : forall a, word a -> word (av_srli64 a 32).
Proof. intros. apply word_srli64; [ assumption | lia ]. Qed.

Lemma word_srli32_16 : forall a, word a -> word (av_srli32x2 a 16).
Proof. intros. apply word_srli32x2; [ assumption | lia ]. Qed.

Lemma F1w : forall a i, word a -> 0 <= i ->
  wb (av_srli64 a 32) i = if i <? 4 then wb a (i + 4) else 0.
Proof.
  intros a i Ha Hi.
  assert (E : av_srli64 a 32 = a / 2 ^ (8 * 4)) by reflexivity.
  rewrite E. rewrite wb_shift by lia.
  destruct (i <? 4) eqn:Hlt; [ reflexivity | ].
  apply wb_high; [ assumption | ]. apply Z.ltb_ge in Hlt. lia.
Qed.

Lemma F1 : forall a, word a ->
  av_bytes (av_srli64 a 32) = [wb a 4; wb a 5; wb a 6; wb a 7; 0; 0; 0; 0].
Proof.
  intros a Ha. unfold av_bytes. cbn [map].
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  rewrite F1w by (first [ assumption | lia ]).
  reflexivity.
Qed.

Lemma srli32_val : forall a, word a ->
  av_srli32x2 a 16 = (wb a 2 + 256 * wb a 3) + 4294967296 * (wb a 6 + 256 * wb a 7).
Proof.
  intros a Ha. pose proof (pack8_wb a Ha) as HP. unfold pack8 in HP.
  pose proof (wb_range a 0) as R0. pose proof (wb_range a 1) as R1. pose proof (wb_range a 2) as R2.
  pose proof (wb_range a 3) as R3. pose proof (wb_range a 4) as R4. pose proof (wb_range a 5) as R5.
  pose proof (wb_range a 6) as R6. pose proof (wb_range a 7) as R7.
  unfold byte in R0, R1, R2, R3, R4, R5, R6, R7.
  change (2^8) with 256 in HP; change (2^16) with 65536 in HP; change (2^24) with 16777216 in HP;
  change (2^32) with 4294967296 in HP; change (2^40) with 1099511627776 in HP;
  change (2^48) with 281474976710656 in HP; change (2^56) with 72057594037927936 in HP.
  unfold av_srli32x2. change (2^32) with 4294967296. change (2^16) with 65536.
  assert (E1 : a mod 4294967296 = wb a 0 + 256 * wb a 1 + 65536 * wb a 2 + 16777216 * wb a 3) by zlia.
  assert (E2 : a / 4294967296 = wb a 4 + 256 * wb a 5 + 65536 * wb a 6 + 16777216 * wb a 7) by zlia.
  assert (E3 : a mod 4294967296 / 65536 = wb a 2 + 256 * wb a 3) by (rewrite E1; zlia).
  assert (E4 : a / 4294967296 / 65536 = wb a 6 + 256 * wb a 7) by (rewrite E2; zlia).
  rewrite E3, E4. reflexivity.
Qed.

Lemma av_bytes_pack8_list : forall l, Zlength l = 8 -> Forall byte l ->
  av_bytes (pack8 (fun i => Znth i l 0)) = l.
Proof.
  intros l HL HF.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_av_bytes. lia.
  - intros k Hk. rewrite Zlength_av_bytes in Hk.
    rewrite Znth_av_bytes by lia. rewrite wb_pack8; [ reflexivity | | lia ].
    intros j Hj. apply Forall_byte_Znth; [ assumption | lia ].
Qed.

Lemma F2 : forall a, word a ->
  av_bytes (av_srli32x2 a 16) = [wb a 2; wb a 3; 0; 0; wb a 6; wb a 7; 0; 0].
Proof.
  intros a Ha.
  set (L := [wb a 2; wb a 3; 0; 0; wb a 6; wb a 7; 0; 0]).
  assert (Hv : av_srli32x2 a 16 = pack8 (fun i => Znth i L 0)).
  { rewrite srli32_val by assumption. rewrite pack8_nest. cbv beta.
    assert (e0 : Znth 0 L 0 = wb a 2) by reflexivity.
    assert (e1 : Znth 1 L 0 = wb a 3) by reflexivity.
    assert (e2 : Znth 2 L 0 = 0) by reflexivity.
    assert (e3 : Znth 3 L 0 = 0) by reflexivity.
    assert (e4 : Znth 4 L 0 = wb a 6) by reflexivity.
    assert (e5 : Znth 5 L 0 = wb a 7) by reflexivity.
    assert (e6 : Znth 6 L 0 = 0) by reflexivity.
    assert (e7 : Znth 7 L 0 = 0) by reflexivity.
    rewrite e0, e1, e2, e3, e4, e5, e6, e7. lia. }
  rewrite Hv. apply av_bytes_pack8_list.
  - reflexivity.
  - subst L. repeat constructor; try apply wb_range; unfold byte; lia.
Qed.

Lemma ext8_0 : forall a b, av_ext8 a b 0 = Znth 0 (av_bytes a) 0.
Proof. intros. reflexivity. Qed.

(* the C tail: r = remaining batch (0 < r < 16); vector = pair of 64-bit words *)
Definition bit_set (r m : Z) : bool := negb (Z.land r m =? 0).

Definition pc8 (a0 a1 r : Z) : list Z := if bit_set r 8 then sublist 0 8 (av_bytes a0) else [].
Definition nx8 (a0 a1 r : Z) : Z * Z := if bit_set r 8 then (a1, a1) else (a0, a1).
Definition pc4 (a0 a1 r : Z) : list Z := if bit_set r 4 then sublist 0 4 (av_bytes a0) else [].
Definition nx4 (a0 a1 r : Z) : Z * Z :=
  if bit_set r 4 then (av_srli64 a0 32, av_srli64 a1 32) else (a0, a1).
Definition pc2 (a0 a1 r : Z) : list Z := if bit_set r 2 then sublist 0 2 (av_bytes a0) else [].
Definition nx2 (a0 a1 r : Z) : Z * Z :=
  if bit_set r 2 then (av_srli32x2 a0 16, av_srli32x2 a1 16) else (a0, a1).
Definition pc1 (a0 a1 r : Z) : list Z := if bit_set r 1 then [av_ext8 a0 a1 0] else [].

Definition tail_list (y0 y1 r : Z) : list Z :=
  let s1 := nx8 y0 y1 r in
  let s2 := nx4 (fst s1) (snd s1) r in
  let s3 := nx2 (fst s2) (snd s2) r in
  pc8 y0 y1 r ++ pc4 (fst s1) (snd s1) r ++ pc2 (fst s2) (snd s2) r ++ pc1 (fst s3) (snd s3) r.

Ltac eval_bits := repeat match goal with
  | |- context [bit_set ?r ?m] =>
      let v := eval vm_compute in (bit_set r m) in change (bit_set r m) with v end.

Ltac wtac := repeat first [ assumption | apply word_srli64_32 | apply word_srli32_16 ].

Theorem tail_list_correct : forall y0 y1 r, word y0 -> word y1 -> 0 <= r < 16 ->
  tail_list y0 y1 r = sublist 0 r (av_bytes y0 ++ av_bytes y1).
Proof.
  intros y0 y1 r H0 H1 Hr.
  destruct (cases16 r Hr) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]];
    subst r;
    unfold tail_list, pc8, nx8, pc4, nx4, pc2, nx2, pc1; eval_bits; cbv iota beta zeta; cbn [fst snd];
    repeat first [ rewrite ext8_0 | rewrite F2 by wtac | rewrite F1 by wtac | rewrite F1w by (first [ assumption | lia ]) ];
    cbv beta iota; reflexivity.
Qed.

(* per-step piece lemmas (bytes of the shifted vector in terms of the old one) *)
Lemma piece_unpackhi : forall a0 a1, word a0 -> word a1 ->
  av_bytes a1 = sublist 8 16 (av_bytes a0 ++ av_bytes a1).
Proof.
  intros a0 a1 H0 H1. unfold av_bytes. cbn [map]. reflexivity.
Qed.

Lemma piece_srli64_32 : forall a, word a ->
  sublist 0 4 (av_bytes (av_srli64 a 32)) = sublist 4 8 (av_bytes a).
Proof.
  intros a Ha. rewrite F1 by assumption. unfold av_bytes. cbn [map].
  reflexivity.
Qed.

Lemma piece_srli32x2_16 : forall a, word a ->
  sublist 0 2 (av_bytes (av_srli32x2 a 16)) = sublist 2 4 (av_bytes a)
  /\ sublist 4 6 (av_bytes (av_srli32x2 a 16)) = sublist 6 8 (av_bytes a).
Proof.
  intros a Ha. rewrite F2 by assumption. unfold av_bytes. cbn [map].
  split; reflexivity.
Qed.

Lemma piece_ext8 : forall a0 a1, av_ext8 a0 a1 0 = Znth 0 (av_bytes a0) 0.
Proof. intros. reflexivity. Qed.

Print Assumptions W16_bytes.
Print Assumptions W16_word.
Print Assumptions av_bytes_W16.
Print Assumptions chunk16.
Print Assumptions chunk32.
Print Assumptions tail_list_correct.
Print Assumptions piece_unpackhi.
Print Assumptions piece_srli64_32.
Print Assumptions piece_srli32x2_16.
