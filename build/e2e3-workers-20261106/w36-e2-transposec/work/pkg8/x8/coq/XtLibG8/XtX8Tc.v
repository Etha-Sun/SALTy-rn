(* Tail of the x8 unit: what the four blocks write are the right rows of the right column; the chains of the blocks. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From XtLib Require Import XtX86 XtX86Net XtX86Col XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From SimpleC.SL Require Import Mem.
From XtLibG8 Require Import XtX8Net XtX8Chain XtX8ChainW XtX8Sh XtX8Tl XtX8Tb.
Import ListNotations.
Local Open Scope Z_scope.

Lemma bits16 : forall bh, 0 <= bh < 16 ->
  bh = Z.land bh 8 + Z.land bh 4 + Z.land bh 2 + Z.land bh 1 /\
  (Z.land bh 8 = 0 \/ Z.land bh 8 = 8) /\ (Z.land bh 4 = 0 \/ Z.land bh 4 = 4) /\ (Z.land bh 2 = 0 \/ Z.land bh 2 = 2) /\ (Z.land bh 1 = 0 \/ Z.land bh 1 = 1).
Proof.
  intros bh H.
  assert (bh = 0 \/ bh = 1 \/ bh = 2 \/ bh = 3 \/ bh = 4 \/ bh = 5 \/ bh = 6 \/ bh = 7 \/ bh = 8 \/ bh = 9 \/ bh = 10 \/ bh = 11 \/ bh = 12 \/ bh = 13 \/ bh = 14 \/ bh = 15) as Hc by lia.
  destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]]];
  vm_compute; repeat split; first [ reflexivity | (left; reflexivity) | (right; reflexivity) ].
Qed.

Lemma mod_trunc : forall w Mo c t, 0 < Mo -> 0 < c -> c * 256 * t = Mo -> ((w mod Mo) / c) mod 256 = (w / c) mod 256.
Proof.
  intros w Mo c t HMo Hc Hct.
  pose proof (Z.div_mod w Mo ltac:(lia)) as D. set (q := w / Mo) in *. set (r := w mod Mo) in *.
  assert (Hw : w = (256 * t * q) * c + r) by (rewrite D; rewrite <- Hct; ring).
  assert (Hd : w / c = 256 * t * q + r / c) by (rewrite Hw at 1; rewrite Z.div_add_l by lia; reflexivity).
  rewrite Hd. replace (256 * t * q + r / c) with (r / c + (t * q) * 256) by ring. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma s32_mod : forall w Mo u, 0 < Mo -> Mo * u = M32 -> (s32 w) mod Mo = w mod Mo.
Proof.
  intros w Mo u HMo Hu. unfold s32. destruct (w <? 2147483648).
  - reflexivity.
  - replace (w - M32) with (w + (- u) * Mo) by (rewrite <- Hu; ring). rewrite Z.mod_add by lia. reflexivity.
Qed.

(* the stores: the bytes of a lane of the register *)
Lemma le_bytes32_k : forall w k, 0 <= k < 4 -> Znth k (le_bytes_u (unsigned_last_nbits (s32 w) 32) 4) 0 = X86Base.byte w k.
Proof.
  intros w k Hk. unfold le_bytes_u, cagen. change (Zseq 0 (Z.to_nat 4)) with (Zseq 0 (Z.to_nat 4)).
  change (map (fun k0 : Z => (unsigned_last_nbits (s32 w) 32 / 256 ^ k0) mod 256) (Zseq 0 (Z.to_nat 4))) with (agen 4 (fun k0 : Z => (unsigned_last_nbits (s32 w) 32 / 256 ^ k0) mod 256)).
  rewrite Znth_agen by lia. unfold unsigned_last_nbits, X86Base.byte.
  replace (2 ^ 32) with (4294967296) by reflexivity.
  rewrite (s32_mod w 4294967296 1) by (try lia; reflexivity).
  assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as Hc by lia.
  destruct Hc as [-> | [-> | [-> | ->]]]; cbn [Z.pow Pos.pow Pos.iter Pos.mul];
  [ exact (mod_trunc w 4294967296 1 16777216 ltac:(lia) ltac:(lia) ltac:(lia))
  | exact (mod_trunc w 4294967296 256 65536 ltac:(lia) ltac:(lia) ltac:(lia))
  | exact (mod_trunc w 4294967296 65536 256 ltac:(lia) ltac:(lia) ltac:(lia))
  | exact (mod_trunc w 4294967296 16777216 1 ltac:(lia) ltac:(lia) ltac:(lia)) ].
Qed.

Lemma le_bytes16_k : forall w k, 0 <= k < 2 -> Znth k (le_bytes_u (unsigned_last_nbits (s32 w) 16) 2) 0 = X86Base.byte w k.
Proof.
  intros w k Hk. unfold le_bytes_u, cagen.
  change (map (fun k0 : Z => (unsigned_last_nbits (s32 w) 16 / 256 ^ k0) mod 256) (Zseq 0 (Z.to_nat 2))) with (agen 2 (fun k0 : Z => (unsigned_last_nbits (s32 w) 16 / 256 ^ k0) mod 256)).
  rewrite Znth_agen by lia. unfold unsigned_last_nbits, X86Base.byte.
  replace (2 ^ 16) with 65536 by reflexivity.
  rewrite (s32_mod w 65536 65536) by (try lia; reflexivity).
  assert (k = 0 \/ k = 1) as Hc by lia.
  destruct Hc as [-> | ->]; cbn [Z.pow Pos.pow Pos.iter Pos.mul];
  [ exact (mod_trunc w 65536 1 256 ltac:(lia) ltac:(lia) ltac:(lia))
  | exact (mod_trunc w 65536 256 1 ltac:(lia) ltac:(lia) ltac:(lia)) ].
Qed.

Lemma le_byte8 : forall w, Znth 0 [unsigned_last_nbits (s32 w) 8] 0 = X86Base.byte w 0.
Proof.
  intros w. unfold unsigned_last_nbits, X86Base.byte. replace (2 ^ 8) with 256 by reflexivity.
  rewrite (s32_mod w 256 16777216) by (try lia; reflexivity).
  simpl (Znth 0 [w mod 256] 0). simpl (256 ^ 0). rewrite Z.div_1_r. reflexivity.
Qed.

Lemma xt_nwT_xb : forall IN gb irow IS bh U c m, xt_bytes IN = 1 -> 0 <= c < 16 -> 0 <= m -> m < bh -> bh <= 15 ->
  xb (xt_nwT IN gb irow IS bh U c) m = Znth ((irow + m) * IS + gb + c) IN 0.
Proof.
  intros IN gb irow IS bh U c m Hb Hc Hm0 Hm Hbh. unfold xt_nwT. rewrite xt_nw_xb by lia.
  assert (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7 \/ m = 8 \/ m = 9 \/ m = 10 \/ m = 11 \/ m = 12 \/ m = 13 \/ m = 14) as Hcase by lia.
  destruct Hcase as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]];
  unfold xt_LT;
  match goal with |- context [?a <? 15] => rewrite (proj2 (Z.ltb_lt a 15) ltac:(lia)) end; cbv iota;
  rewrite xt_min_id by lia; unfold xt_LD; rewrite loadb_xb by assumption; f_equal; ring.
Qed.

Lemma xb_lane0 : forall R k, 0 <= k < 4 -> xb R k = X86Base.byte (Znth 0 R 0) k.
Proof.
  intros R k Hk. unfold xb. rewrite (Z.div_small k 4) by lia. rewrite (Z.mod_small k 4) by lia. reflexivity.
Qed.

Lemma xt_D8_col : forall IN gb irow IS bh U c, xt_bytes IN = 1 -> 0 <= c < 16 -> 8 <= bh -> bh <= 15 ->
  xt_D8 IN gb irow IS bh U c = xt_colL IN IS (gb + c) irow 8.
Proof.
  intros IN gb irow IS bh U c Hb Hc H8 Hbh. unfold xt_D8, xt_rg0. apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. rewrite Zlength_xt_colL by lia. reflexivity.
  - intros m Hm. rewrite Zlength_x86_store_bytes_u in Hm by lia.
    rewrite x86_store_bytes_u_Znth by lia. rewrite xt_nwT_xb by (first [ assumption | lia ]).
    unfold xt_colL. rewrite Znth_xt_gen by lia. f_equal. ring.
Qed.

Lemma xt_D4_col : forall IN gb irow IS bh U b8 c, xt_bytes IN = 1 -> 0 <= c < 16 -> (b8 = 0 \/ b8 = 8) -> b8 + 4 <= bh -> bh <= 15 ->
  xt_D4 IN gb irow IS bh U b8 c = xt_colL IN IS (gb + c) (irow + b8) 4.
Proof.
  intros IN gb irow IS bh U b8 c Hb Hc H8 Hle Hbh. unfold xt_D4, xt_rg1. apply xt_gen_ext.
  - rewrite Zlength_le_bytes_u by lia. rewrite Zlength_xt_colL by lia. reflexivity.
  - intros m Hm. rewrite Zlength_le_bytes_u in Hm by lia. unfold x86_mm_cvtsi128_si32.
    rewrite le_bytes32_k by lia. rewrite <- xb_lane0 by lia. rewrite xb_R1 by lia.
    unfold xt_colL. rewrite Znth_xt_gen by lia.
    destruct H8 as [-> | ->]; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite xt_nwT_xb by (first [ assumption | lia ]); f_equal; ring.
Qed.

Lemma xt_D2_col : forall IN gb irow IS bh U b8 b4 c, xt_bytes IN = 1 -> 0 <= c < 16 -> (b8 = 0 \/ b8 = 8) -> (b4 = 0 \/ b4 = 4) -> b8 + b4 + 2 <= bh -> bh <= 15 ->
  xt_D2 IN gb irow IS bh U b8 b4 c = xt_colL IN IS (gb + c) (irow + b8 + b4) 2.
Proof.
  intros IN gb irow IS bh U b8 b4 c Hb Hc H8 H4 Hle Hbh. unfold xt_D2, xt_rg2. apply xt_gen_ext.
  - rewrite Zlength_le_bytes_u by lia. rewrite Zlength_xt_colL by lia. reflexivity.
  - intros m Hm. rewrite Zlength_le_bytes_u in Hm by lia. unfold x86_mm_cvtsi128_si32.
    rewrite le_bytes16_k by lia. rewrite <- xb_lane0 by lia. rewrite xb_R2 by (first [ apply lane_ok_nwT | lia ]).
    unfold xt_colL. rewrite Znth_xt_gen by lia.
    destruct H8 as [-> | ->]; destruct H4 as [-> | ->]; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite xb_R1 by lia; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite xt_nwT_xb by (first [ assumption | lia ]); f_equal; ring.
Qed.

Lemma xt_D1_col : forall IN gb irow IS bh U b8 b4 b2 c, xt_bytes IN = 1 -> 0 <= c < 16 -> (b8 = 0 \/ b8 = 8) -> (b4 = 0 \/ b4 = 4) -> (b2 = 0 \/ b2 = 2) -> b8 + b4 + b2 + 1 <= bh -> bh <= 15 ->
  xt_D1 IN gb irow IS bh U b8 b4 b2 c = xt_colL IN IS (gb + c) (irow + b8 + b4 + b2) 1.
Proof.
  intros IN gb irow IS bh U b8 b4 b2 c Hb Hc H8 H4 H2 Hle Hbh. unfold xt_D1, xt_rg3. apply xt_gen_ext.
  - rewrite Zlength_xt_colL by lia. reflexivity.
  - intros m Hm. rewrite Zlength_cons, Zlength_nil in Hm. assert (m = 0) by lia. subst m. unfold x86_mm_cvtsi128_si32.
    rewrite le_byte8. rewrite <- (xb_lane0 _ 0) by lia. rewrite xb_R3 by lia.
    unfold xt_colL. rewrite Znth_xt_gen by lia.
    destruct H8 as [-> | ->]; destruct H4 as [-> | ->]; destruct H2 as [-> | ->]; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite xb_R2 by (first [ apply lane_ok_nwT | lia ]); cbn [Z.eqb Pos.eqb]; cbv iota; rewrite xb_R1 by lia; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite xt_nwT_xb by (first [ assumption | lia ]); f_equal; ring.
Qed.
