(* NEON tail: lane stores (u32/u16 lane 0 of a reinterpreted vector, then vext rotation) emit the first k bytes. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas NeonLists ElemBridge NeonBlocks.
Import ListNotations.
Open Scope Z_scope.

Definition neon_tail_bytes (v : list Z) (k : Z) : list Z :=
  let c4 := negb (Z.eqb (Z.land k 4) 0) in
  let c2 := negb (Z.eqb (Z.land k 2) 0) in
  let c1 := negb (Z.eqb (Z.land k 1) 0) in
  let o1 := if c4 then neon_st1_lane_u32 (neon_reinterpret_u32_s8 v) 0 else [] in
  let v1 := if c4 then neon_ext_s8 v v 4 else v in
  let o2 := if c2 then neon_st1_lane_u16 (neon_reinterpret_u16_s8 v1) 0 else [] in
  let v2 := if c2 then neon_ext_s8 v1 v1 2 else v1 in
  let o3 := if c1 then neon_st1_lane_s8 v2 0 else [] in
  o1 ++ o2 ++ o3.

Ltac norm_flags := repeat match goal with
  | |- context[negb (Z.eqb (Z.land ?a ?b) 0)] =>
      let r := eval vm_compute in (negb (Z.eqb (Z.land a b) 0)) in
      change (negb (Z.eqb (Z.land a b) 0)) with r
  end.

Lemma sgn8_uwrap : forall x, i8 x -> sgn 8 (uwrap 8 x) = x.
Proof.
  intros x H. unfold sgn, i8 in *. rewrite swrap_uwrap by lia.
  apply swrap_id; [lia | change (2^(8-1)) with 128; lia].
Qed.

Lemma bytes4 : forall a b c d, i8 a -> i8 b -> i8 c -> i8 d ->
  map (sgn 8) (lanes_of_word 8 4 (pack_lanes 8 [uwrap 8 a; uwrap 8 b; uwrap 8 c; uwrap 8 d])) = [a; b; c; d].
Proof.
  intros a b c d Ha Hb Hc Hd.
  change 4%nat with (length [uwrap 8 a; uwrap 8 b; uwrap 8 c; uwrap 8 d]) at 1.
  rewrite lanes_of_word_pack.
  - cbn [map]. rewrite !sgn8_uwrap by assumption. reflexivity.
  - lia.
  - repeat constructor; apply uwrap_bounds; lia.
Qed.

Lemma bytes2 : forall a b, i8 a -> i8 b ->
  map (sgn 8) (lanes_of_word 8 2 (pack_lanes 8 [uwrap 8 a; uwrap 8 b])) = [a; b].
Proof.
  intros a b Ha Hb.
  change 2%nat with (length [uwrap 8 a; uwrap 8 b]) at 1.
  rewrite lanes_of_word_pack.
  - cbn [map]. rewrite !sgn8_uwrap by assumption. reflexivity.
  - lia.
  - repeat constructor; apply uwrap_bounds; lia.
Qed.

Lemma neon_tail_bytes_ok : forall v k, length v = 8%nat -> Forall i8 v -> 1 <= k <= 7 ->
  neon_tail_bytes v k = firstn (Z.to_nat k) v.
Proof.
  intros v k Hl F Hk.
  do 8 (destruct v as [|? v]; [simpl in Hl; lia|]). destruct v; [|simpl in Hl; lia].
  inversion F as [|? ? I0 F1]; subst. inversion F1 as [|? ? I1 F2]; subst.
  inversion F2 as [|? ? I2 F3]; subst. inversion F3 as [|? ? I3 F4]; subst.
  inversion F4 as [|? ? I4 F5]; subst. inversion F5 as [|? ? I5 F6]; subst.
  inversion F6 as [|? ? I6 F7]; subst. inversion F7 as [|? ? I7 F8]; subst.
  assert (K : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  unfold neon_tail_bytes. cbv zeta.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; norm_flags; cbv iota;
    unfold neon_st1_lane_u32, neon_st1_lane_u16, neon_st1_lane_s8, neon_reinterpret_u32_s8, neon_reinterpret_u16_s8, neon_ext_s8;
    cbn [chunk map firstn skipn app nth length Z.to_nat Pos.to_nat Pos.iter_op Nat.add].
  all: rewrite ?bytes4, ?bytes2 by assumption.
  all: reflexivity.
Qed.

Lemma neon_lane_i8 : forall p a b, i8 (neon_lane p a b).
Proof.
  intros p a b. unfold neon_lane, i8. cbv zeta.
  pose proof (ssat_range 8 (ssat 16 (ssat 16 (neon_rshl_s32_lane (swrap 32 (swrap 16 (swrap 8 a - swrap 8 (p_azp p)) * swrap 32 (p_am p) )
       + swrap 32 (swrap 16 (swrap 8 b - swrap 8 (p_bzp p)) * swrap 32 (p_bm p)))
       (swrap 32 (- p_shift p))) + swrap 16 (p_ozp p)))) ltac:(lia).
  pose proof (swrap_bounds 8 (p_omin p) ltac:(lia)).
  pose proof (swrap_bounds 8 (p_omax p) ltac:(lia)).
  change (2^(8-1)) with 128 in *.
  lia.
Qed.
