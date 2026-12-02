(* AVX2 mul32 ld64 u16: the lane-level pipeline of one 8-element step and one 16-element step
   equals the per-element model avx_elem (ElemBridge), for any parameters whose shift is in 0..31
   and whose byte/halfword parameters are in the C-typed ranges. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas AvxLists ElemBridge.
Import ListNotations.
Open Scope Z_scope.

Definition inr (w : Z) (l : list Z) : Prop := Forall (fun x => 0 <= x < 2^w) l.
Definition i8 (x : Z) : Prop := -128 <= x <= 127.

Lemma wrap32_swrap : forall x, wrap32 x = swrap 32 x.
Proof. intros. reflexivity. Qed.

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2^n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

Lemma uwrap_uwrap : forall n x, 0 <= n -> uwrap n (uwrap n x) = uwrap n x.
Proof. intros. unfold uwrap. apply Z.mod_mod. pose proof (pow2_pos n H). lia. Qed.

Lemma uwrap_add_r : forall n u v, 0 <= n -> uwrap n (u + uwrap n v) = uwrap n (u + v).
Proof.
  intros n u v H. unfold uwrap. pose proof (pow2_pos n H).
  rewrite Zplus_mod, Z.mod_mod by lia. rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma uwrap_add_l : forall n u v, 0 <= n -> uwrap n (uwrap n u + v) = uwrap n (u + v).
Proof. intros. rewrite Z.add_comm, uwrap_add_r, Z.add_comm by auto. reflexivity. Qed.

Lemma uwrap_add_mid : forall n u v w, 0 <= n -> uwrap n (u + uwrap n v + w) = uwrap n (u + v + w).
Proof.
  intros n u v w H. replace (u + uwrap n v + w) with ((u + w) + uwrap n v) by lia.
  rewrite uwrap_add_r by auto. f_equal. lia.
Qed.

Lemma uwrap_add_first : forall n u v w, 0 <= n -> uwrap n (uwrap n u + v + w) = uwrap n (u + v + w).
Proof.
  intros n u v w H. replace (uwrap n u + v + w) with (uwrap n u + (v + w)) by lia.
  rewrite uwrap_add_l by auto. f_equal. lia.
Qed.

Lemma uwrap_mul_r : forall n u v, 0 <= n -> uwrap n (u * uwrap n v) = uwrap n (u * v).
Proof.
  intros n u v H. unfold uwrap. pose proof (pow2_pos n H).
  rewrite Zmult_mod, Z.mod_mod by lia. rewrite <- Zmult_mod. reflexivity.
Qed.

Lemma uwrap_mul_l : forall n u v, 0 <= n -> uwrap n (uwrap n u * v) = uwrap n (u * v).
Proof. intros. rewrite Z.mul_comm, uwrap_mul_r, Z.mul_comm by auto. reflexivity. Qed.

Lemma swrap_uwrap_sgn : forall n x, 0 < n -> swrap n (uwrap n x) = swrap n x.
Proof. exact swrap_uwrap. Qed.

Lemma inr_map_uwrap : forall w (f : Z -> Z) l, 0 < w -> inr w (map (fun x => uwrap w (f x)) l).
Proof.
  intros w f l H. induction l as [|a l IH]; simpl; constructor; [apply uwrap_bounds; auto | exact IH].
Qed.

Lemma inr_map2_uwrap : forall w (f : Z -> Z -> Z) l m, 0 < w -> inr w (map2 (fun x y => uwrap w (f x y)) l m).
Proof.
  intros w f l. induction l as [|a l IH]; intros m H; simpl; [constructor|].
  destruct m; [constructor|]. constructor; [apply uwrap_bounds; auto | apply IH; auto].
Qed.

Lemma inr_map2_gen : forall w (g : Z -> Z -> Z) l m, (forall x y, 0 <= g x y < 2^w) -> inr w (map2 g l m).
Proof.
  intros w g l. induction l as [|a l IH]; intros m H; simpl; [constructor|].
  destruct m; [constructor|]. constructor; [apply H | apply IH; auto].
Qed.

Lemma lanes_app : forall w k a b, lanes_of_words w k (a ++ b) = lanes_of_words w k a ++ lanes_of_words w k b.
Proof. intros. unfold lanes_of_words. apply flat_map_app. Qed.

Lemma length_map2 : forall {A B C} (f : A -> B -> C) l m, length (map2 f l m) = Nat.min (length l) (length m).
Proof.
  intros A B C f l. induction l as [|a l IH]; intros m; simpl; [reflexivity|].
  destruct m; simpl; [reflexivity|]. rewrite IH. reflexivity.
Qed.

(* ---------- cvtepi8_epi32 (loadl_epi64 p) ---------- *)
Lemma cvt_load : forall bs, (8 <= length bs)%nat -> Forall i8 (firstn 8 bs) ->
  avx_cvtepi8_epi32 (avx_loadl_epi64 bs) = map (uwrap 32) (firstn 8 bs).
Proof.
  intros bs Hl F. unfold avx_cvtepi8_epi32, avx_loadl_epi64.
  set (L := map (uwrap 8) (firstn 8 bs)).
  assert (HL : length L = 8%nat) by (unfold L; rewrite length_map, length_firstn; lia).
  assert (HR : inr 8 L).
  { unfold L, inr. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as [y [<- Hy]].
    apply uwrap_bounds. lia. }
  rewrite lanes_app, words_lanes_roundtrip by (try lia; try exact HR; rewrite HL; exists 2%nat; reflexivity).
  rewrite firstn_app, HL. rewrite Nat.sub_diag. rewrite firstn_O, app_nil_r.
  rewrite firstn_all2 by lia. unfold L. rewrite map_map.
  apply map_ext_in. intros b Hb. rewrite Forall_forall in F. specialize (F b Hb).
  unfold sgn. rewrite swrap_uwrap by lia. rewrite swrap_id by (unfold i8 in F; lia).
  reflexivity.
Qed.

(* ---------- broadcast lanes ---------- *)
Lemma lanes16_set1 : forall v, lanes_of_words 16 2 (avx_cast256_128 (avx_set1_epi16 v)) = repeat (uwrap 16 v) 8.
Proof.
  intros v. unfold avx_cast256_128, avx_set1_epi16, nrep, lanes_of_words.
  set (u := uwrap 16 v).
  assert (Hu : 0 <= u < 2^16) by (unfold u; apply uwrap_bounds; lia).
  assert (H : lanes_of_word 16 2 (u * (1 + 2^16)) = [u; u]).
  { replace (u * (1 + 2^16)) with (pack_lanes 16 [u; u]); [|cbn [pack_lanes]; rewrite !Z.mod_small by lia; ring].
    replace 2%nat with (length [u; u]) by reflexivity. apply lanes_of_word_pack; [lia|].
    repeat constructor; lia. }
  cbn [firstn repeat flat_map]. rewrite H. reflexivity.
Qed.

Lemma lanes8_set1 : forall v, lanes_of_words 8 4 (avx_set1_epi8 v) = repeat (uwrap 8 v) 16.
Proof.
  intros v. unfold avx_set1_epi8, nrep, lanes_of_words.
  set (u := uwrap 8 v).
  assert (Hu : 0 <= u < 2^8) by (unfold u; apply uwrap_bounds; lia).
  assert (H : lanes_of_word 8 4 (u * 16843009) = [u; u; u; u]).
  { replace (u * 16843009) with (pack_lanes 8 [u; u; u; u]); [|cbn [pack_lanes]; rewrite !Z.mod_small by lia; ring].
    replace 4%nat with (length [u; u; u; u]) by reflexivity. apply lanes_of_word_pack; [lia|].
    repeat constructor; lia. }
  cbn [repeat flat_map]. rewrite H. reflexivity.
Qed.

Lemma pow2_5 : 2^5 = 32.
Proof. reflexivity. Qed.

Lemma sra_set1 : forall a s, 0 <= s <= 31 ->
  avx_sra_epi32 a (avx_set1_epi64x s) = map (fun x => uwrap 32 (Z.shiftr (sgn 32 x) s)) a.
Proof.
  intros a s H. unfold avx_sra_epi32, avx_set1_epi64x. cbn [nth].
  assert (Hs32 : s < 2^32) by (apply Z.lt_le_trans with 32; [lia|]; change (2^32) with 4294967296; lia).
  assert (E1 : uwrap 32 s = s) by (apply uwrap_id; lia).
  assert (E2 : uwrap 32 (Z.shiftr s 32) = 0).
  { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. reflexivity. }
  rewrite E1, E2. replace (s + 2^32 * 0) with s by lia.
  assert (Hg : Z.gtb s 31 = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  rewrite Hg. reflexivity.
Qed.

(* ---------- one lane of the AVX2 pipeline ---------- *)
Definition avx_sr (p : params) (a b : Z) : Z :=
  let acc := uwrap 32 (uwrap 32 (uwrap 32 (p_bias p) + uwrap 32 (uwrap 32 a * uwrap 32 (p_am p)))
                       + uwrap 32 (uwrap 32 b * uwrap 32 (p_bm p))) in
  uwrap 32 (Z.shiftr (sgn 32 acc) (p_shift p)).

Definition avx_lane (p : params) (a b : Z) : Z :=
  let sr := avx_sr p a b in
  let q := uwrap 16 (ssat 16 (sgn 32 sr)) in
  let r := uwrap 16 (ssat 16 (sgn 16 q + sgn 16 (uwrap 16 (p_ozp p)))) in
  let t := uwrap 8 (ssat 8 (sgn 16 r)) in
  let m := uwrap 8 (Z.max (sgn 8 t) (sgn 8 (uwrap 8 (p_omin p)))) in
  let n := uwrap 8 (Z.min (sgn 8 m) (sgn 8 (uwrap 8 (p_omax p)))) in
  sgn 8 n.

Lemma div_pow2_range : forall x s, -(2^31) <= x < 2^31 -> 0 <= s -> -(2^31) <= x / 2^s < 2^31.
Proof.
  intros x s Hx Hs.
  assert (Hd : 1 <= 2^s) by (apply Z.le_trans with (2^0); [reflexivity | apply Z.pow_le_mono_r; lia]).
  assert (Hp : 0 < 2^s) by lia.
  destruct (Z_le_gt_dec 0 x).
  - assert (x / 2^s <= x) by (apply Z.div_le_upper_bound; [lia | nia]).
    pose proof (Z.div_pos x (2^s) l Hp). lia.
  - assert (-(2^31) <= x / 2^s) by (apply Z.div_le_lower_bound; [lia | nia]).
    assert (x / 2^s <= 0) by (apply Z.div_le_upper_bound; [lia | nia]).
    pose proof (pow2_pos 31 ltac:(lia)). lia.
Qed.

Lemma sat_ssat : forall n x, sat n x = ssat n x.
Proof. reflexivity. Qed.

Lemma avx_acc_lane : forall p a b,
  swrap 32 (uwrap 32 (uwrap 32 (uwrap 32 (p_bias p) + uwrap 32 (uwrap 32 a * uwrap 32 (p_am p)))
                      + uwrap 32 (uwrap 32 b * uwrap 32 (p_bm p)))) = avx_acc p a b.
Proof.
  intros p a b. unfold avx_acc. rewrite wrap32_sum3.
  assert (E : uwrap 32 (uwrap 32 (uwrap 32 (p_bias p) + uwrap 32 (uwrap 32 a * uwrap 32 (p_am p)))
                        + uwrap 32 (uwrap 32 b * uwrap 32 (p_bm p)))
            = uwrap 32 (p_bias p + a * p_am p + b * p_bm p)).
  { rewrite !uwrap_mul_l, !uwrap_mul_r by lia.
    repeat (first [rewrite uwrap_add_l by lia | rewrite uwrap_add_r by lia]).
    rewrite uwrap_add_first by lia. rewrite uwrap_add_mid by lia. reflexivity. }
  rewrite E. rewrite swrap_uwrap by lia. reflexivity.
Qed.

Lemma avx_lane_ok : forall p a b,
  0 <= p_shift p <= 31 -> i8 (p_omin p) -> i8 (p_omax p) -> -(2^15) <= p_ozp p < 2^15 ->
  avx_lane p a b = avx_elem p a b.
Proof.
  intros p a b Hs Hmin Hmax Hz. unfold avx_lane, avx_sr, avx_elem. cbv zeta.
  set (accw := uwrap 32 (uwrap 32 (uwrap 32 (p_bias p) + uwrap 32 (uwrap 32 a * uwrap 32 (p_am p)))
                       + uwrap 32 (uwrap 32 b * uwrap 32 (p_bm p)))).
  set (acc := avx_acc p a b).
  assert (HA : sgn 32 accw = acc) by (unfold sgn, accw, acc; apply avx_acc_lane).
  rewrite HA.
  assert (Hacc : -(2^31) <= acc < 2^31).
  { rewrite <- HA. unfold sgn. pose proof (swrap_bounds 32 accw ltac:(lia)).
    change (2^(32-1)) with (2^31) in H. lia. }
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (div_pow2_range acc (p_shift p) Hacc ltac:(lia)) as Hq.
  set (q0 := acc / 2^(p_shift p)) in *.
  assert (H1 : sgn 32 (uwrap 32 q0) = q0) by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; [lia | change (2^(32-1)) with (2^31); lia]).
  rewrite H1.
  assert (H2 : sgn 16 (uwrap 16 (ssat 16 q0)) = ssat 16 q0)
    by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_ssat; lia).
  rewrite H2.
  assert (H3 : sgn 16 (uwrap 16 (p_ozp p)) = p_ozp p)
    by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; [lia | change (2^(16-1)) with (2^15); lia]).
  rewrite H3.
  set (r0 := ssat 16 (ssat 16 q0 + p_ozp p)).
  assert (H4 : sgn 16 (uwrap 16 r0) = r0)
    by (unfold sgn, r0; rewrite swrap_uwrap by lia; apply swrap_ssat; lia).
  rewrite H4.
  set (t0 := ssat 8 r0).
  assert (Ht : -(2^7) <= t0 < 2^7) by (unfold t0; pose proof (ssat_range 8 r0 ltac:(lia)); change (2^(8-1)) with (2^7) in H; lia).
  assert (H5 : sgn 8 (uwrap 8 t0) = t0) by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; lia).
  rewrite H5.
  assert (H6 : sgn 8 (uwrap 8 (p_omin p)) = p_omin p)
    by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; [lia | unfold i8 in Hmin; change (2^(8-1)) with (2^7); lia]).
  assert (H7 : sgn 8 (uwrap 8 (p_omax p)) = p_omax p)
    by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; [lia | unfold i8 in Hmax; change (2^(8-1)) with (2^7); lia]).
  rewrite H6, H7.
  assert (H8 : sgn 8 (uwrap 8 (Z.max t0 (p_omin p))) = Z.max t0 (p_omin p))
    by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; [lia | unfold i8 in Hmin; change (2^(8-1)) with (2^7); lia]).
  rewrite H8.
  assert (H9 : sgn 8 (uwrap 8 (Z.min (Z.max t0 (p_omin p)) (p_omax p))) = Z.min (Z.max t0 (p_omin p)) (p_omax p))
    by (unfold sgn; rewrite swrap_uwrap by lia; apply swrap_id; [lia | unfold i8 in Hmax; change (2^(8-1)) with (2^7); lia]).
  rewrite H9.
  unfold clampmm. rewrite !sat_ssat.
  rewrite Z.min_comm. reflexivity.
Qed.

(* ---------- stages ---------- *)
Ltac lens := repeat (rewrite ?length_map2, ?length_map, ?repeat_length, ?length_app, ?length_firstn, ?length_skipn); try lia.

Lemma div_of : forall n k, n = (k * 2)%nat -> Nat.divide 2 n.
Proof. intros. subst. exists k. lia. Qed.

Lemma div4_of : forall n k, n = (k * 4)%nat -> Nat.divide 4 n.
Proof. intros. subst. exists k. lia. Qed.

Lemma stage_adds : forall S o, length S = 8%nat ->
  avx_adds_epi16_128 (avx_packs_epi32_128 (avx_cast256_128 S) (avx_extracti128_hi S)) (avx_cast256_128 (avx_set1_epi16 o))
  = words_of_lanes 16 2 (map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
        (map (fun v => uwrap 16 (ssat 16 (sgn 32 v))) S) (repeat (uwrap 16 o) 8)).
Proof.
  intros S o HS. unfold avx_adds_epi16_128, adds16. rewrite lanes16_set1.
  unfold avx_packs_epi32_128, pack16_of_32, avx_cast256_128, avx_extracti128_hi at 1.
  rewrite firstn_skipn.
  rewrite (words_lanes_roundtrip 16 2) by (first [lia | apply inr_map_uwrap; lia | apply div_of with 4%nat; lens]).
  reflexivity.
Qed.

Lemma stage_pack8 : forall R, length R = 8%nat -> inr 16 R ->
  avx_packs_epi16_128 (words_of_lanes 16 2 R) (words_of_lanes 16 2 R)
  = words_of_lanes 8 4 (map (fun v => uwrap 8 (ssat 8 (sgn 16 v))) (R ++ R)).
Proof.
  intros R HR IR. unfold avx_packs_epi16_128.
  rewrite (words_lanes_roundtrip 16 2) by (first [lia | exact IR | apply div_of with 4%nat; lens]).
  reflexivity.
Qed.

Lemma stage_minmax : forall T u1 u2, length T = 16%nat -> inr 8 T ->
  avx_min_epi8 (avx_max_epi8 (words_of_lanes 8 4 T) (avx_set1_epi8 u1)) (avx_set1_epi8 u2)
  = words_of_lanes 8 4 (map2 (fun x y => uwrap 8 (Z.min (sgn 8 x) (sgn 8 y)))
        (map2 (fun x y => uwrap 8 (Z.max (sgn 8 x) (sgn 8 y))) T (repeat (uwrap 8 u1) 16)) (repeat (uwrap 8 u2) 16)).
Proof.
  intros T u1 u2 HT IT. unfold avx_min_epi8, avx_max_epi8, lane8_op.
  rewrite !lanes8_set1.
  rewrite (words_lanes_roundtrip 8 4 T) by (first [lia | exact IT | apply div4_of with 4%nat; lens]).
  rewrite (words_lanes_roundtrip 8 4) by (first [lia | apply inr_map2_gen; intros; apply uwrap_bounds; lia | apply div4_of with 4%nat; lens]).
  reflexivity.
Qed.

Lemma bytes_words : forall N, length N = 16%nat -> inr 8 N ->
  bytes_of_words (words_of_lanes 8 4 N) = map (sgn 8) N.
Proof.
  intros N HN IN. unfold bytes_of_words.
  rewrite (words_lanes_roundtrip 8 4) by (first [lia | exact IN | apply div4_of with 4%nat; lens]).
  reflexivity.
Qed.

(* ---------- one 8-element step of the AVX2 kernel (also used for the tail) ---------- *)
Definition avx_vacc8 (p : params) (a b : list Z) : list Z :=
  let va := avx_cvtepi8_epi32 (avx_loadl_epi64 a) in
  let vb := avx_cvtepi8_epi32 (avx_loadl_epi64 b) in
  let acc := avx_add_epi32 (avx_add_epi32 (avx_set1_epi32 (p_bias p)) (avx_mullo_epi32 va (avx_set1_epi32 (p_am p))))
                           (avx_mullo_epi32 vb (avx_set1_epi32 (p_bm p))) in
  avx_sra_epi32 acc (avx_set1_epi64x (p_shift p)).

Definition avx_out8 (p : params) (vacc : list Z) : list Z :=
  let vo := avx_adds_epi16_128 (avx_packs_epi32_128 (avx_cast256_128 vacc) (avx_extracti128_hi vacc))
                               (avx_cast256_128 (avx_set1_epi16 (p_ozp p))) in
  let v := avx_packs_epi16_128 vo vo in
  avx_min_epi8 (avx_max_epi8 v (avx_set1_epi8 (p_omin p))) (avx_set1_epi8 (p_omax p)).

Definition avx_block8 (p : params) (a b : list Z) : list Z := avx_out8 p (avx_vacc8 p a b).

Ltac exp8 l := do 8 (destruct l as [|? l]; [simpl in *; try lia|]).

Lemma firstn8_ex : forall (l : list Z), (8 <= length l)%nat ->
  exists x0 x1 x2 x3 x4 x5 x6 x7 r, l = [x0; x1; x2; x3; x4; x5; x6; x7] ++ r.
Proof.
  intros l H. do 8 (destruct l as [|? l]; [simpl in H; lia|]).
  eexists _, _, _, _, _, _, _, _, _. reflexivity.
Qed.

Lemma len8_ex : forall (l : list Z), length l = 8%nat ->
  exists x0 x1 x2 x3 x4 x5 x6 x7, l = [x0; x1; x2; x3; x4; x5; x6; x7].
Proof.
  intros l H. do 8 (destruct l as [|? l]; [simpl in H; lia|]).
  destruct l; [|simpl in H; lia].
  eexists _, _, _, _, _, _, _, _. reflexivity.
Qed.

Lemma vacc8_lanes : forall p a b, 0 <= p_shift p <= 31 ->
  (8 <= length a)%nat -> (8 <= length b)%nat -> Forall i8 (firstn 8 a) -> Forall i8 (firstn 8 b) ->
  avx_vacc8 p a b = map2 (avx_sr p) (firstn 8 a) (firstn 8 b).
Proof.
  intros p a b Hs Ha Hb Fa Fb. unfold avx_vacc8.
  rewrite cvt_load by auto. rewrite cvt_load by auto. rewrite sra_set1 by auto.
  destruct (firstn8_ex a Ha) as (a0&a1&a2&a3&a4&a5&a6&a7&ra&->).
  destruct (firstn8_ex b Hb) as (b0&b1&b2&b3&b4&b5&b6&b7&rb&->).
  cbn [app firstn map map2 avx_set1_epi32 nrep repeat avx_mullo_epi32 avx_add_epi32].
  reflexivity.
Qed.

Definition avx_params_ok (p : params) : Prop :=
  0 <= p_shift p <= 31 /\ i8 (p_omin p) /\ i8 (p_omax p) /\ -(2^15) <= p_ozp p < 2^15.

Theorem avx_block8_bytes : forall p a b, avx_params_ok p ->
  (8 <= length a)%nat -> (8 <= length b)%nat -> Forall i8 (firstn 8 a) -> Forall i8 (firstn 8 b) ->
  bytes_of_words (avx_block8 p a b)
  = map2 (avx_lane p) (firstn 8 a) (firstn 8 b) ++ map2 (avx_lane p) (firstn 8 a) (firstn 8 b).
Proof.
  intros p a b (Hs & Hmin & Hmax & Hz) Ha Hb Fa Fb.
  unfold avx_block8, avx_out8. cbv zeta.
  rewrite vacc8_lanes by auto.
  assert (HA : length (firstn 8 a) = 8%nat) by (rewrite length_firstn; lia).
  assert (HB : length (firstn 8 b) = 8%nat) by (rewrite length_firstn; lia).
  set (A := firstn 8 a) in *. set (B := firstn 8 b) in *.
  set (S := map2 (avx_sr p) A B).
  assert (HS : length S = 8%nat) by (unfold S; lens).
  rewrite stage_adds by exact HS.
  set (R := map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
                 (map (fun v => uwrap 16 (ssat 16 (sgn 32 v))) S) (repeat (uwrap 16 (p_ozp p)) 8)).
  assert (HR : length R = 8%nat) by (unfold R; lens).
  assert (IR : inr 16 R) by (unfold R; apply inr_map2_gen; intros; apply uwrap_bounds; lia).
  rewrite stage_pack8 by auto.
  set (T := map (fun v => uwrap 8 (ssat 8 (sgn 16 v))) (R ++ R)).
  assert (HT : length T = 16%nat) by (unfold T; lens).
  assert (IT : inr 8 T) by (unfold T; apply inr_map_uwrap; lia).
  rewrite stage_minmax by auto.
  set (N := map2 (fun x y => uwrap 8 (Z.min (sgn 8 x) (sgn 8 y)))
                 (map2 (fun x y => uwrap 8 (Z.max (sgn 8 x) (sgn 8 y))) T (repeat (uwrap 8 (p_omin p)) 16))
                 (repeat (uwrap 8 (p_omax p)) 16)).
  assert (HN : length N = 16%nat) by (unfold N; lens).
  assert (IN : inr 8 N) by (unfold N; apply inr_map2_gen; intros; apply uwrap_bounds; lia).
  rewrite bytes_words by auto.
  unfold N, T, R, S.
  destruct (len8_ex A HA) as (a0&a1&a2&a3&a4&a5&a6&a7&HA').
  destruct (len8_ex B HB) as (b0&b1&b2&b3&b4&b5&b6&b7&HB').
  rewrite HA', HB'.
  cbn [app map map2 repeat].
  unfold avx_lane.
  reflexivity.
Qed.

