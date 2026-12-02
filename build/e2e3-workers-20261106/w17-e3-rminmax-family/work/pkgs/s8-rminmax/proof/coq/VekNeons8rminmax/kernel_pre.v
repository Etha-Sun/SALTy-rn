Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec NeonModel NeonLanes.
From VekNeon Require Import neon_char_strategy_goal neon_char_strategy_proof.
From VekNeons8rminmax Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Ltac szn := repeat (first [rewrite sizeof_char in * | rewrite sizeof_uchar in * | rewrite Z.quot_1_r in * | rewrite Z.mul_1_r in *]).
Ltac sbst := repeat match goal with H : ?a = _ |- _ => is_var a; subst a end.
Ltac fin1 := first [ reflexivity | lia
  | (rewrite Znth_vgen by lia; first [reflexivity | lia | (f_equal; try f_equal; lia)]) ].
Ltac char_rng v H :=
  match goal with
  | |- context[store_char ?x v] => prop_apply (store_char_range x v); Intros_p H
  end.
Ltac char_ranges_done :=
  try (change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *).
Ltac uchar_rng v H :=
  match goal with
  | |- context[store_uchar ?x v] => prop_apply (store_uchar_range x v); Intros_p H
  end.
Ltac uchar_ranges_done :=
  try (change Byte.max_unsigned with 255 in *).

Lemma s8_id : forall x, -128 <= x <= 127 -> signed_last_nbits x 8 = x.
Proof.
  intros x H. apply signed_last_nbits_eq; [lia|].
  replace (2 ^ (8 - 1)) with 128 by reflexivity. lia.
Qed.

Lemma u8_id : forall x, 0 <= x <= 255 -> unsigned_last_nbits x 8 = x.
Proof.
  intros x H. apply unsigned_last_nbits_eq.
  replace (2 ^ 8) with 256 by reflexivity. lia.
Qed.

Lemma merge_cell_s8 : forall x n m a l, 0 <= n < m ->
  (x + n) # Char |-> a ** CharArray.missing_i x n 0 m l |-- CharArray.full x m (replace_Znth n a l).
Proof.
  intros. pose proof (CharArray.missing_i_merge_to_full x n m a l H) as M. cbv beta in M.
  rewrite sizeof_char, Z.mul_1_r in M. exact M.
Qed.

Lemma lane_of_pack_s8 : forall w m0 m1 m2 m3 m4 m5 m6 m7, w = pack8 m0 m1 m2 m3 m4 m5 m6 m7 ->
  ((-128) <= m0 <= 127 /\ (-128) <= m1 <= 127 /\ (-128) <= m2 <= 127 /\ (-128) <= m3 <= 127 /\
   (-128) <= m4 <= 127 /\ (-128) <= m5 <= 127 /\ (-128) <= m6 <= 127 /\ (-128) <= m7 <= 127) ->
  lane8s w 0 = m0 /\ lane8s w 1 = m1 /\ lane8s w 2 = m2 /\ lane8s w 3 = m3 /\
  lane8s w 4 = m4 /\ lane8s w 5 = m5 /\ lane8s w 6 = m6 /\ lane8s w 7 = m7.
Proof.
  intros w m0 m1 m2 m3 m4 m5 m6 m7 -> (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  apply lane8s_pack8; assumption.
Qed.

Ltac rngs := repeat split; try unfold zmax; try unfold zmin;
  repeat match goal with |- context[lane8s ?w ?k] =>
    let H := fresh "R" in pose proof (lane8s_range w k) as H; generalize dependent (lane8s w k) end;
  intros; lia.
Lemma lane_inv_ranges_min : forall init A pos m off V n, lane_inv_min init A pos m off V ->
  (-128) <= init <= 127 -> s8_list A n -> pos <= n -> forall j, 0 <= j < 16 -> (-128) <= Znth j V 0 <= 127.
Proof.
  intros init A pos m off V n H Hi HA Hp j Hj. eapply lane_inv_range_s8_min; [exact H | exact Hi | | exact Hj].
  intros i Hi'. apply HA. lia.
Qed.

Ltac vrng_min V :=
  match goal with
  | H : lane_inv_min ?i ?A ?p ?m ?o V, HA : s8_list ?A ?n |- _ =>
    let HR := fresh "HVr" in
    pose proof (lane_inv_ranges_min i A p m o V n H ltac:(lia) HA ltac:(lia)) as HR;
    pose proof (HR 0 ltac:(lia)); pose proof (HR 1 ltac:(lia)); pose proof (HR 2 ltac:(lia)); pose proof (HR 3 ltac:(lia));
    pose proof (HR 4 ltac:(lia)); pose proof (HR 5 ltac:(lia)); pose proof (HR 6 ltac:(lia)); pose proof (HR 7 ltac:(lia));
    pose proof (HR 8 ltac:(lia)); pose proof (HR 9 ltac:(lia)); pose proof (HR 10 ltac:(lia)); pose proof (HR 11 ltac:(lia));
    pose proof (HR 12 ltac:(lia)); pose proof (HR 13 ltac:(lia)); pose proof (HR 14 ltac:(lia)); pose proof (HR 15 ltac:(lia));
    clear HR
  end.
Lemma lane_inv_ranges_max : forall init A pos m off V n, lane_inv_max init A pos m off V ->
  (-128) <= init <= 127 -> s8_list A n -> pos <= n -> forall j, 0 <= j < 16 -> (-128) <= Znth j V 0 <= 127.
Proof.
  intros init A pos m off V n H Hi HA Hp j Hj. eapply lane_inv_range_s8_max; [exact H | exact Hi | | exact Hj].
  intros i Hi'. apply HA. lia.
Qed.

Ltac vrng_max V :=
  match goal with
  | H : lane_inv_max ?i ?A ?p ?m ?o V, HA : s8_list ?A ?n |- _ =>
    let HR := fresh "HVr" in
    pose proof (lane_inv_ranges_max i A p m o V n H ltac:(lia) HA ltac:(lia)) as HR;
    pose proof (HR 0 ltac:(lia)); pose proof (HR 1 ltac:(lia)); pose proof (HR 2 ltac:(lia)); pose proof (HR 3 ltac:(lia));
    pose proof (HR 4 ltac:(lia)); pose proof (HR 5 ltac:(lia)); pose proof (HR 6 ltac:(lia)); pose proof (HR 7 ltac:(lia));
    pose proof (HR 8 ltac:(lia)); pose proof (HR 9 ltac:(lia)); pose proof (HR 10 ltac:(lia)); pose proof (HR 11 ltac:(lia));
    pose proof (HR 12 ltac:(lia)); pose proof (HR 13 ltac:(lia)); pose proof (HR 14 ltac:(lia)); pose proof (HR 15 ltac:(lia));
    clear HR
  end.
