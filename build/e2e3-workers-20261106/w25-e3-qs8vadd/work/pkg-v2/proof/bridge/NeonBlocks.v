(* NEON ld64 u32: the lane-level pipeline of one 8-element step, one 16-element half-step and the
   32-element block equals the per-lane model neon_lane, which equals neon_elem (ElemBridge) on the init image. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas NeonLists ElemBridge.
Import ListNotations.
Open Scope Z_scope.

Definition neon_lane (p : params) (a b : Z) : Z :=
  let xa := swrap 16 (swrap 8 a - swrap 8 (p_azp p)) in
  let xb := swrap 16 (swrap 8 b - swrap 8 (p_bzp p)) in
  let m1 := swrap 32 (xa * swrap 32 (p_am p)) in
  let acc := swrap 32 (m1 + swrap 32 (xb * swrap 32 (p_bm p))) in
  let r := neon_rshl_s32_lane acc (swrap 32 (- p_shift p)) in
  let q := ssat 16 (ssat 16 r + swrap 16 (p_ozp p)) in
  Z.min (Z.max (ssat 8 q) (swrap 8 (p_omin p))) (swrap 8 (p_omax p)).

Definition neon_q8 (p : params) (a b : list Z) : list Z :=
  let va := neon_ld1_s8 a in
  let vb := neon_ld1_s8 b in
  let vxa := neon_subl_s8 va (neon_dup_n_s8_8 (p_azp p)) in
  let vxb := neon_subl_s8 vb (neon_dup_n_s8_8 (p_bzp p)) in
  let am := neon_dup_n_s32_4 (p_am p) in
  let bm := neon_dup_n_s32_4 (p_bm p) in
  let sh := neon_dup_n_s32_4 (- p_shift p) in
  let acc_lo := neon_mulq_s32 (neon_movl_s16 (neon_get_low 4 vxa)) am in
  let acc_hi := neon_mulq_s32 (neon_movl_s16 (neon_get_high 4 vxa)) am in
  let acc_lo := neon_mlaq_s32 acc_lo (neon_movl_s16 (neon_get_low 4 vxb)) bm in
  let acc_hi := neon_mlaq_s32 acc_hi (neon_movl_s16 (neon_get_high 4 vxb)) bm in
  let acc_lo := neon_rshlq_s32 acc_lo sh in
  let acc_hi := neon_rshlq_s32 acc_hi sh in
  neon_qaddq_s16 (neon_combine (neon_qmovn_s32 acc_lo) (neon_qmovn_s32 acc_hi)) (neon_dup_n_s16_8 (p_ozp p)).

Definition neon_fin8 (p : params) (q : list Z) : list Z :=
  let o := neon_qmovn_s16 q in
  let o := neon_max_s8 o (neon_get_low 8 (neon_dup_n_s8_16 (p_omin p))) in
  neon_min_s8 o (neon_get_low 8 (neon_dup_n_s8_16 (p_omax p))).

Definition neon_block8 (p : params) (a b : list Z) : list Z := neon_fin8 p (neon_q8 p a b).

Definition neon_fin16 (p : params) (q0 q1 : list Z) : list Z :=
  let o := neon_combine (neon_qmovn_s16 q0) (neon_qmovn_s16 q1) in
  let o := neon_max_s8 o (neon_dup_n_s8_16 (p_omin p)) in
  neon_min_s8 o (neon_dup_n_s8_16 (p_omax p)).

Definition neon_block16 (p : params) (a b : list Z) : list Z :=
  neon_fin16 p (neon_q8 p a b) (neon_q8 p (skipn 8 a) (skipn 8 b)).

Definition neon_block32 (p : params) (a b : list Z) : list Z :=
  neon_block16 p a b ++ neon_block16 p (skipn 16 a) (skipn 16 b).

Lemma firstn8_ex : forall (l : list Z), (8 <= length l)%nat ->
  exists x0 x1 x2 x3 x4 x5 x6 x7 r, l = [x0; x1; x2; x3; x4; x5; x6; x7] ++ r.
Proof.
  intros l H. do 8 (destruct l as [|? l]; [simpl in H; lia|]).
  eexists _, _, _, _, _, _, _, _, _. reflexivity.
Qed.

Lemma firstn16_ex : forall (l : list Z), (16 <= length l)%nat ->
  exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 r,
    l = [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14; x15] ++ r.
Proof.
  intros l H. do 16 (destruct l as [|? l]; [simpl in H; lia|]).
  eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _. reflexivity.
Qed.

Theorem neon_block8_lanes : forall p a b, (8 <= length a)%nat -> (8 <= length b)%nat ->
  neon_block8 p a b = map2 (neon_lane p) (firstn 8 a) (firstn 8 b).
Proof.
  intros p a b Ha Hb.
  destruct (firstn8_ex a Ha) as (a0&a1&a2&a3&a4&a5&a6&a7&ra&->).
  destruct (firstn8_ex b Hb) as (b0&b1&b2&b3&b4&b5&b6&b7&rb&->).
  unfold neon_block8, neon_fin8, neon_q8, neon_lane.
  cbn [app firstn skipn map map2 repeat nrep neon_ld1_s8 neon_subl_s8 neon_dup_n_s8_8 neon_dup_n_s8_16 neon_dup_n_s16_8 neon_dup_n_s32_4
       neon_get_low neon_get_high neon_movl_s16 neon_mulq_s32 neon_mlaq_s32 neon_rshlq_s32 neon_qmovn_s32 neon_qmovn_s16
       neon_combine neon_qaddq_s16 neon_max_s8 neon_min_s8].
  reflexivity.
Qed.

Theorem neon_block16_lanes : forall p a b, (16 <= length a)%nat -> (16 <= length b)%nat ->
  neon_block16 p a b = map2 (neon_lane p) (firstn 16 a) (firstn 16 b).
Proof.
  intros p a b Ha Hb.
  destruct (firstn16_ex a Ha) as (a0&a1&a2&a3&a4&a5&a6&a7&a8&a9&a10&a11&a12&a13&a14&a15&ra&->).
  destruct (firstn16_ex b Hb) as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&rb&->).
  unfold neon_block16, neon_fin16, neon_q8, neon_lane.
  cbn [app firstn skipn map map2 repeat nrep neon_ld1_s8 neon_subl_s8 neon_dup_n_s8_8 neon_dup_n_s8_16 neon_dup_n_s16_8 neon_dup_n_s32_4
       neon_get_low neon_get_high neon_movl_s16 neon_mulq_s32 neon_mlaq_s32 neon_rshlq_s32 neon_qmovn_s32 neon_qmovn_s16
       neon_combine neon_qaddq_s16 neon_max_s8 neon_min_s8].
  reflexivity.
Qed.

Lemma map2_app : forall {A B C} (f : A -> B -> C) l1 l2 m1 m2, length l1 = length m1 ->
  map2 f (l1 ++ l2) (m1 ++ m2) = map2 f l1 m1 ++ map2 f l2 m2.
Proof.
  intros A B C f l1. induction l1 as [|x l1 IH]; intros l2 m1 m2 H; destruct m1; simpl in H; try discriminate.
  - reflexivity.
  - simpl. rewrite IH by lia. reflexivity.
Qed.

Lemma firstn_split : forall (l : list Z) n m, firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  intros l n. revert l. induction n as [|n IH]; intros l m; destruct l as [|x l]; cbn [firstn skipn app Nat.add]; try reflexivity.
  - rewrite firstn_nil. reflexivity.
  - f_equal. apply IH.
Qed.

Theorem neon_block32_lanes : forall p a b, (32 <= length a)%nat -> (32 <= length b)%nat ->
  neon_block32 p a b = map2 (neon_lane p) (firstn 32 a) (firstn 32 b).
Proof.
  intros p a b Ha Hb. unfold neon_block32.
  rewrite neon_block16_lanes by (rewrite ?length_skipn; lia).
  rewrite neon_block16_lanes by (rewrite ?length_skipn; lia).
  replace 32%nat with (16 + 16)%nat by reflexivity.
  rewrite (firstn_split a), (firstn_split b). rewrite map2_app by (rewrite !length_firstn; lia).
  reflexivity.
Qed.

(* ---------- the lane equals the element model on the init image ---------- *)
Definition i8 (x : Z) : Prop := -128 <= x <= 127.

Definition neon_params_ok (p : params) : Prop :=
  init_image p /\ i8 (p_omin p) /\ i8 (p_omax p) /\ -(2^15) <= p_ozp p < 2^15.

Lemma neon_lane_ok : forall p a b, neon_params_ok p -> i8 a -> i8 b -> neon_lane p a b = neon_elem p a b.
Proof.
  intros p a b (Hi & Hmin & Hmax & Hz) Ha Hb.
  destruct Hi as (Hs & Hm1 & Hm2 & Hazp & Hbzp & Hbias).
  unfold i8 in *.
  assert (Em1 : swrap 32 (p_am p) = p_am p).
  { apply swrap_id; [lia|]. change (2^(32-1)) with 2147483648. apply Z.abs_le in Hm1. change (2^21) with 2097152 in Hm1. lia. }
  assert (Em2 : swrap 32 (p_bm p) = p_bm p).
  { apply swrap_id; [lia|]. change (2^(32-1)) with 2147483648. apply Z.abs_le in Hm2. change (2^21) with 2097152 in Hm2. lia. }
  assert (Ea : swrap 8 a = a) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  assert (Eb : swrap 8 b = b) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  assert (Eza : swrap 8 (p_azp p) = p_azp p) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  assert (Ezb : swrap 8 (p_bzp p) = p_bzp p) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  assert (Exa : swrap 16 (a - p_azp p) = a - p_azp p) by (apply swrap_id; [lia | change (2^(16-1)) with 32768; lia]).
  assert (Exb : swrap 16 (b - p_bzp p) = b - p_bzp p) by (apply swrap_id; [lia | change (2^(16-1)) with 32768; lia]).
  assert (Esh : swrap 32 (- p_shift p) = - p_shift p) by (apply swrap_id; [lia | change (2^(32-1)) with 2147483648; lia]).
  assert (Esh8 : swrap 8 (- p_shift p) = - p_shift p) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  assert (Ez : swrap 16 (p_ozp p) = p_ozp p) by (apply swrap_id; [lia | change (2^(16-1)) with 32768; lia]).
  assert (Emin : swrap 8 (p_omin p) = p_omin p) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  assert (Emax : swrap 8 (p_omax p) = p_omax p) by (apply swrap_id; [lia | change (2^(8-1)) with 128; lia]).
  unfold neon_lane, neon_elem, neon_acc, clampmm, neon_rshl_s32_lane, srshr.
  rewrite Em1, Em2, Ea, Eb, Eza, Ezb, Exa, Exb, Esh, Esh8, Ez, Emin, Emax.
  assert (Hneg : (- p_shift p <? 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hneg.
  replace (- - p_shift p - 1) with (p_shift p - 1) by lia.
  replace (- - p_shift p) with (p_shift p) by lia.
  unfold wrap32. change (2^(32-1)) with (2^31).
  unfold swrap. change (2^(32-1)) with (2^31).
  unfold sat. rewrite Z.min_comm. reflexivity.
Qed.
