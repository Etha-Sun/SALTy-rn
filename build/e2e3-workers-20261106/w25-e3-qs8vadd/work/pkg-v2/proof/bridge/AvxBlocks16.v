(* AVX2 mul32 ld64 u16, 16-element step (part 2 of AvxBlocks). *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas AvxLists ElemBridge AvxBlocks.
Import ListNotations.
Open Scope Z_scope.

(* ---------- 16-element step: lane bookkeeping across the 256-bit pack and the 32-bit shuffle ---------- *)
Lemma length_lanes_of_word : forall w k x, length (lanes_of_word w k x) = k.
Proof. intros. unfold lanes_of_word. rewrite length_map, length_seq. reflexivity. Qed.

Lemma lanes_firstn : forall w k n ws,
  lanes_of_words w k (firstn n ws) = firstn (n * k) (lanes_of_words w k ws).
Proof.
  intros w k n ws. revert n. induction ws as [|x ws IH]; intros n; destruct n as [|n].
  - reflexivity.
  - unfold lanes_of_words; cbn [flat_map]; rewrite !firstn_nil; try reflexivity.
  - reflexivity.
  - unfold lanes_of_words in *. cbn [flat_map firstn]. rewrite IH. rewrite Nat.mul_succ_l.
    rewrite firstn_app, length_lanes_of_word.
    rewrite (firstn_all2 (lanes_of_word w k x)) by (rewrite length_lanes_of_word; lia).
    replace (n * k + k - k)%nat with (n * k)%nat by lia. reflexivity.
Qed.

Lemma lanes_skipn : forall w k n ws,
  lanes_of_words w k (skipn n ws) = skipn (n * k) (lanes_of_words w k ws).
Proof.
  intros w k n ws. revert n. induction ws as [|x ws IH]; intros n; destruct n as [|n].
  - reflexivity.
  - unfold lanes_of_words; cbn [flat_map]; rewrite !skipn_nil; try reflexivity.
  - reflexivity.
  - unfold lanes_of_words in *. cbn [flat_map skipn]. rewrite IH. rewrite Nat.mul_succ_l.
    rewrite skipn_app, length_lanes_of_word.
    rewrite (skipn_all2 (lanes_of_word w k x)) by (rewrite length_lanes_of_word; lia).
    replace (n * k + k - k)%nat with (n * k)%nat by lia. reflexivity.
Qed.

Lemma lanes16_set1_256 : forall v, lanes_of_words 16 2 (avx_set1_epi16 v) = repeat (uwrap 16 v) 16.
Proof.
  intros v. unfold avx_set1_epi16, nrep, lanes_of_words.
  set (u := uwrap 16 v).
  assert (Hu : 0 <= u < 2^16) by (unfold u; apply uwrap_bounds; lia).
  assert (H : lanes_of_word 16 2 (u * (1 + 2^16)) = [u; u]).
  { replace (u * (1 + 2^16)) with (pack_lanes 16 [u; u]); [|cbn [pack_lanes]; rewrite !Z.mod_small by lia; ring].
    replace 2%nat with (length [u; u]) by reflexivity. apply lanes_of_word_pack; [lia|].
    repeat constructor; lia. }
  cbn [repeat flat_map]. rewrite H. reflexivity.
Qed.

Definition q16 (v : Z) : Z := uwrap 16 (ssat 16 (sgn 32 v)).

Lemma lanes_packs256 : forall S0 S1, length S0 = 8%nat -> length S1 = 8%nat ->
  lanes_of_words 16 2 (avx_packs_epi32_256 S0 S1)
  = map q16 (firstn 4 S0 ++ firstn 4 S1 ++ skipn 4 S0 ++ skipn 4 S1).
Proof.
  intros S0 S1 H0 H1. unfold avx_packs_epi32_256, pack16_of_32. rewrite lanes_app.
  rewrite !(words_lanes_roundtrip 16 2) by (first [lia | apply inr_map_uwrap; lia | apply div_of with 4%nat; lens]).
  rewrite <- map_app, <- !app_assoc. reflexivity.
Qed.

Lemma lanes_adds256 : forall S0 S1 o, length S0 = 8%nat -> length S1 = 8%nat ->
  lanes_of_words 16 2 (avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 o))
  = map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
         (map q16 (firstn 4 S0 ++ firstn 4 S1 ++ skipn 4 S0 ++ skipn 4 S1)) (repeat (uwrap 16 o) 16).
Proof.
  intros S0 S1 o H0 H1. unfold avx_adds_epi16_256, adds16.
  rewrite lanes_packs256 by auto. rewrite lanes16_set1_256.
  rewrite (words_lanes_roundtrip 16 2) by (first [lia | apply inr_map2_gen; intros; apply uwrap_bounds; lia | apply div_of with 8%nat; lens]).
  reflexivity.
Qed.

Lemma shuffle_view : forall P, length P = 16%nat ->
  avx_shuffle_epi32 (words_of_lanes 8 4 P) 216
  = words_of_lanes 8 4 (firstn 4 P ++ firstn 4 (skipn 8 P) ++ firstn 4 (skipn 4 P) ++ skipn 12 P).
Proof.
  intros P H. do 16 (destruct P as [|? P]; [simpl in H; lia|]). destruct P; [|simpl in H; lia].
  reflexivity.
Qed.

Lemma stage16_pack8 : forall S0 S1 o, length S0 = 8%nat -> length S1 = 8%nat ->
  let R := map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
         (map q16 (firstn 4 S0 ++ firstn 4 S1 ++ skipn 4 S0 ++ skipn 4 S1)) (repeat (uwrap 16 o) 16) in
  let vo := avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 o) in
  lanes_of_words 8 4 (avx_packs_epi16_128 (avx_cast256_128 vo) (avx_extracti128_hi vo))
  = map (fun v => uwrap 8 (ssat 8 (sgn 16 v))) R.
Proof.
  intros S0 S1 o H0 H1 R vo.
  assert (HR : length R = 16%nat) by (unfold R; lens).
  unfold avx_packs_epi16_128, avx_cast256_128, avx_extracti128_hi.
  rewrite lanes_firstn, lanes_skipn, firstn_skipn.
  subst vo. rewrite lanes_adds256 by auto. fold R.
  rewrite (words_lanes_roundtrip 8 4) by (first [lia | apply inr_map_uwrap; lia | apply div4_of with 4%nat; rewrite length_map; lia]).
  reflexivity.
Qed.

Lemma stage16_pack8w : forall S0 S1 o, length S0 = 8%nat -> length S1 = 8%nat ->
  let R := map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
         (map q16 (firstn 4 S0 ++ firstn 4 S1 ++ skipn 4 S0 ++ skipn 4 S1)) (repeat (uwrap 16 o) 16) in
  let vo := avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 o) in
  avx_packs_epi16_128 (avx_cast256_128 vo) (avx_extracti128_hi vo)
  = words_of_lanes 8 4 (map (fun v => uwrap 8 (ssat 8 (sgn 16 v))) R).
Proof.
  intros S0 S1 o H0 H1 R vo.
  unfold avx_packs_epi16_128, avx_cast256_128, avx_extracti128_hi.
  rewrite lanes_firstn, lanes_skipn, firstn_skipn.
  subst vo. rewrite lanes_adds256 by auto. fold R.
  reflexivity.
Qed.

Definition avx_block16 (p : params) (a b : list Z) : list Z :=
  let S0 := avx_vacc8 p a b in
  let S1 := avx_vacc8 p (skipn 8 a) (skipn 8 b) in
  let vo := avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 (p_ozp p)) in
  let v := avx_shuffle_epi32 (avx_packs_epi16_128 (avx_cast256_128 vo) (avx_extracti128_hi vo)) 216 in
  avx_min_epi8 (avx_max_epi8 v (avx_set1_epi8 (p_omin p))) (avx_set1_epi8 (p_omax p)).

Lemma firstn16_ex : forall (l : list Z), (16 <= length l)%nat ->
  exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 r,
    l = [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14; x15] ++ r.
Proof.
  intros l H. do 16 (destruct l as [|? l]; [simpl in H; lia|]).
  eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _. reflexivity.
Qed.

Lemma split16 : forall (a : list Z), (16 <= length a)%nat -> Forall i8 (firstn 16 a) ->
  Forall i8 (firstn 8 a) /\ Forall i8 (firstn 8 (skipn 8 a)).
Proof.
  intros a Ha F. rewrite <- (firstn_skipn 8 (firstn 16 a)) in F. apply Forall_app in F.
  rewrite firstn_firstn in F.
  replace (Nat.min 8 16) with 8%nat in F by reflexivity.
  assert (E : firstn 8 (skipn 8 a) = skipn 8 (firstn 16 a)) by exact (firstn_skipn_comm 8 8 a).
  rewrite E. exact F.
Qed.

Lemma Forall_firstn : forall {A} (f : A -> Prop) n (l : list A), Forall f l -> Forall f (firstn n l).
Proof.
  intros A f n. induction n as [|n IH]; intros l H; simpl; [constructor|].
  destruct l as [|x l]; [constructor|]. inversion H; subst. constructor; [assumption | apply IH; assumption].
Qed.

Lemma Forall_skipn : forall {A} (f : A -> Prop) n (l : list A), Forall f l -> Forall f (skipn n l).
Proof.
  intros A f n. induction n as [|n IH]; intros l H; simpl; [assumption|].
  destruct l as [|x l]; [constructor|]. inversion H; subst. apply IH; assumption.
Qed.

Lemma inr_shuf : forall P, inr 8 P ->
  inr 8 (firstn 4 P ++ firstn 4 (skipn 8 P) ++ firstn 4 (skipn 4 P) ++ skipn 12 P).
Proof.
  intros P IP. unfold inr in IP |- *.
  apply Forall_app. split; [apply Forall_firstn; exact IP|].
  apply Forall_app. split; [apply Forall_firstn; apply Forall_skipn; exact IP|].
  apply Forall_app. split; [apply Forall_firstn; apply Forall_skipn; exact IP|].
  apply Forall_skipn. exact IP.
Qed.

Definition avx_tl (p : params) (sr : Z) : Z :=
  let q := uwrap 16 (ssat 16 (sgn 32 sr)) in
  let r := uwrap 16 (ssat 16 (sgn 16 q + sgn 16 (uwrap 16 (p_ozp p)))) in
  let t := uwrap 8 (ssat 8 (sgn 16 r)) in
  let m := uwrap 8 (Z.max (sgn 8 t) (sgn 8 (uwrap 8 (p_omin p)))) in
  let n := uwrap 8 (Z.min (sgn 8 m) (sgn 8 (uwrap 8 (p_omax p)))) in
  sgn 8 n.

Lemma avx_lane_tl : forall p a b, avx_lane p a b = avx_tl p (avx_sr p a b).
Proof. intros. cbv beta zeta delta [avx_lane avx_tl]. reflexivity. Qed.

Lemma tail16_abs : forall p S0 S1, length S0 = 8%nat -> length S1 = 8%nat ->
  bytes_of_words
    (avx_min_epi8
       (avx_max_epi8
          (avx_shuffle_epi32
             (avx_packs_epi16_128
                (avx_cast256_128 (avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 (p_ozp p))))
                (avx_extracti128_hi (avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 (p_ozp p))))) 216)
          (avx_set1_epi8 (p_omin p))) (avx_set1_epi8 (p_omax p)))
  = map (avx_tl p) (S0 ++ S1).
Proof.
  intros p S0 S1 H0 H1.
  rewrite stage16_pack8w by auto.
  rewrite shuffle_view by lens.
  rewrite stage_minmax by (first [solve [lens] | apply inr_shuf, inr_map_uwrap; lia]).
  rewrite bytes_words by (first [solve [lens] | apply inr_map2_gen; intros; apply uwrap_bounds; lia]).
  do 8 (destruct S0 as [|? S0]; [simpl in H0; lia|]). destruct S0; [|simpl in H0; lia].
  do 8 (destruct S1 as [|? S1]; [simpl in H1; lia|]). destruct S1; [|simpl in H1; lia].
  cbn [app firstn skipn map map2 repeat].
  cbv beta zeta delta [avx_tl q16].
  reflexivity.
Qed.

Lemma tail16_words : forall p S0 S1, length S0 = 8%nat -> length S1 = 8%nat ->
  exists N, length N = 16%nat /\ inr 8 N /\
  avx_min_epi8
       (avx_max_epi8
          (avx_shuffle_epi32
             (avx_packs_epi16_128
                (avx_cast256_128 (avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 (p_ozp p))))
                (avx_extracti128_hi (avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 (p_ozp p))))) 216)
          (avx_set1_epi8 (p_omin p))) (avx_set1_epi8 (p_omax p))
  = words_of_lanes 8 4 N.
Proof.
  intros p S0 S1 H0 H1.
  rewrite stage16_pack8w by auto.
  rewrite shuffle_view by lens.
  rewrite stage_minmax by (first [solve [lens] | apply inr_shuf, inr_map_uwrap; lia]).
  eexists. split; [|split; [|reflexivity]].
  - lens.
  - apply inr_map2_gen; intros; apply uwrap_bounds; lia.
Qed.

Lemma map2_lane_tl : forall p x y, map2 (avx_lane p) x y = map (avx_tl p) (map2 (avx_sr p) x y).
Proof.
  intros p x. induction x as [|u x IH]; intros y; [reflexivity|].
  destruct y as [|v y]; [reflexivity|]. simpl. rewrite IH, avx_lane_tl. reflexivity.
Qed.

Lemma map2_app_eq : forall (f : Z -> Z -> Z) l1 l2 m1 m2, length l1 = length m1 ->
  map2 f (l1 ++ l2) (m1 ++ m2) = map2 f l1 m1 ++ map2 f l2 m2.
Proof.
  intros f l1. induction l1 as [|x l1 IH]; intros l2 m1 m2 H; destruct m1; simpl in H; try discriminate; simpl; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma firstn16_split : forall (a : list Z), (16 <= length a)%nat -> firstn 16 a = firstn 8 a ++ firstn 8 (skipn 8 a).
Proof.
  intros a Ha. rewrite <- (firstn_skipn 8 (firstn 16 a)) at 1. rewrite firstn_firstn.
  replace (Nat.min 8 16) with 8%nat by reflexivity.
  rewrite (firstn_skipn_comm 8 8 a). reflexivity.
Qed.

Theorem avx_block16_bytes : forall p a b, avx_params_ok p ->
  (16 <= length a)%nat -> (16 <= length b)%nat -> Forall i8 (firstn 16 a) -> Forall i8 (firstn 16 b) ->
  bytes_of_words (avx_block16 p a b)
  = map2 (avx_lane p) (firstn 16 a) (firstn 16 b).
Proof.
  intros p a b Hp Ha Hb Fa Fb.
  destruct Hp as (Hs & Hmin & Hmax & Hz).
  destruct (split16 a Ha Fa) as (Fa0 & Fa1). destruct (split16 b Hb Fb) as (Fb0 & Fb1).
  assert (Ha1 : (8 <= length (skipn 8 a))%nat) by (rewrite length_skipn; lia).
  assert (Hb1 : (8 <= length (skipn 8 b))%nat) by (rewrite length_skipn; lia).
  unfold avx_block16. cbv zeta.
  rewrite (vacc8_lanes p a b) by (first [assumption | lia]).
  rewrite (vacc8_lanes p (skipn 8 a) (skipn 8 b)) by (first [assumption | lia]).
  rewrite tail16_abs by lens.
  rewrite map2_lane_tl, (firstn16_split a Ha), (firstn16_split b Hb), map2_app_eq by lens.
  reflexivity.
Qed.
