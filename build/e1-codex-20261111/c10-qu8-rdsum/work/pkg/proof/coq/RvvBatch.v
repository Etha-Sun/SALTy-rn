From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

(* This is exactly the four pair widen-adds and three u16 adds in Bopt. *)
Definition batch_tree vl (A B C D E F G H : list Z) :=
 rv_vadd_vv_u16_list vl
   (rv_vadd_vv_u16_list vl (rv_vwaddu8_16_list vl A B) (rv_vwaddu8_16_list vl C D))
   (rv_vadd_vv_u16_list vl (rv_vwaddu8_16_list vl E F) (rv_vwaddu8_16_list vl G H)).

Lemma add_mod_left : forall x y m, m <> 0 -> (x mod m + y) mod m = (x+y) mod m.
Proof. intros; apply Z.add_mod_idemp_l; assumption. Qed.
Lemma add_mod_right : forall x y m, m <> 0 -> (x + y mod m) mod m = (x+y) mod m.
Proof. intros; apply Z.add_mod_idemp_r; assumption. Qed.

Lemma batch_tree_lane : forall vl A B C D E F G H j,
 0 <= j < vl ->
 Znth j (batch_tree vl A B C D E F G H) 0 =
 (u8 (Znth j A 0) + u8 (Znth j B 0) + u8 (Znth j C 0) + u8 (Znth j D 0) +
  u8 (Znth j E 0) + u8 (Znth j F 0) + u8 (Znth j G 0) + u8 (Znth j H 0)).
Proof.
 intros vl A B C D E F G H j Hj.
 unfold batch_tree, rv_vadd_vv_u16_list, rv_vwaddu8_16_list, vmap2.
 repeat rewrite Znth_vgen by lia.
 unfold u16.
 repeat first [rewrite add_mod_left by lia | rewrite add_mod_right by lia].
 assert (Ha:0 <= u8 (Znth j A 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (Hb:0 <= u8 (Znth j B 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (Hc:0 <= u8 (Znth j C 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (Hd:0 <= u8 (Znth j D 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (He:0 <= u8 (Znth j E 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (Hf:0 <= u8 (Znth j F 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (Hg:0 <= u8 (Znth j G 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 assert (Hh:0 <= u8 (Znth j H 0) < 256) by (unfold u8;apply Z.mod_pos_bound;lia).
 rewrite (Z.mod_small (u8 (Znth j A 0) + u8 (Znth j B 0)) 65536) by lia.
 rewrite (Z.mod_small (u8 (Znth j C 0) + u8 (Znth j D 0)) 65536) by lia.
 rewrite (Z.mod_small (u8 (Znth j G 0) + u8 (Znth j H 0)) 65536) by lia.
 rewrite Z.mod_small by lia. lia.
Qed.

Lemma batch_tree_bound : forall vl A B C D E F G H j,
 0 <= j < vl -> 0 <= Znth j (batch_tree vl A B C D E F G H) 0 <= 8*255.
Proof.
 intros;rewrite batch_tree_lane by assumption.
 repeat match goal with
 | |- context [u8 ?x] => let HH := fresh in
     assert (HH:0 <= u8 x < 256) by (unfold u8;apply Z.mod_pos_bound;lia);
     generalize dependent (u8 x);intros
 end;lia.
Qed.

(* 256 rows = 32 groups; every intermediate u16 batch stays within 65280. *)
Lemma batch_add_exact : forall count acc step,
 0 <= count < 32 -> 0 <= acc <= count*2040 -> 0 <= step <= 2040 ->
 u16 (acc+step)=acc+step /\ 0 <= acc+step <= (count+1)*2040.
Proof. intros;unfold u16;rewrite Z.mod_small by lia;split;lia. Qed.

Lemma promote_batch : forall acc batch,
 0 <= batch <= 256*255 -> u32 (acc + u16 batch) = u32 (acc+batch).
Proof. intros;unfold u16;rewrite Z.mod_small by lia;reflexivity. Qed.

Lemma tail_promote : forall vl A Acc j,
 0 <= j < vl ->
 Znth j (rv_vwaddu32_16_list vl Acc (rv_vzext8_list vl A)) 0 =
 u32 (Znth j Acc 0 + u8 (Znth j A 0)).
Proof.
 intros;unfold rv_vwaddu32_16_list,rv_vzext8_list,vmap1,vmap2.
 repeat rewrite Znth_vgen by lia.
 unfold u16. rewrite Z.mod_small;[reflexivity|].
 pose proof (Z.mod_pos_bound (Znth j A 0) 256 ltac:(lia));unfold u8;lia.
Qed.

Print Assumptions batch_tree_lane.
Print Assumptions batch_tree_bound.
Print Assumptions batch_add_exact.
Print Assumptions promote_batch.
Print Assumptions tail_promote.
