(* HVX bias helper: bytes_of_words of a window grown by one word. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From CommonLib Require Import CommonLib CommonLibV170.
From VektoRvv Require Import RvvModel RvvArray.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxBias.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma bow_app : forall A B, bytes_of_words (A ++ B) = bytes_of_words A ++ bytes_of_words B.
Proof. intros. unfold bytes_of_words, rv_vreinterpret_u32_u8. apply flat_map_app. Qed.

Lemma bow_one_le : forall w, bytes_of_words (w :: nil) = le_bytes_u w 4.
Proof.
  intros w. unfold bytes_of_words, rv_vreinterpret_u32_u8. simpl flat_map.
  unfold rv_bytes_of_u32, u8, le_bytes_u, cagen. simpl.
  try rewrite app_nil_r. try rewrite Z.div_1_r. reflexivity.
Qed.

Lemma sub_snoc2 : forall (Bl : list Z) S ni, 0 <= S -> 0 <= ni -> S + ni + 1 <= Zlength Bl ->
  sublist S (S + ni + 1) Bl = sublist S (S + ni) Bl ++ Znth (S + ni) Bl 0 :: nil.
Proof.
  intros Bl S ni HS Hni Hl.
  rewrite (sublist_split S (S + ni + 1) (S + ni) Bl) by lia.
  f_equal. apply sublist_single. lia.
Qed.

Lemma bow_snoc_sub : forall (W : list Z) s nb, 0 <= s -> 0 <= nb -> s + nb + 1 <= Zlength W ->
  bytes_of_words (sublist s (s + (nb + 1)) W) = bytes_of_words (sublist s (s + nb) W) ++ le_bytes_u (Znth (s + nb) W 0) 4.
Proof.
  intros W s nb Hs Hnb Hl.
  replace (s + (nb + 1)) with (s + nb + 1) by lia.
  rewrite sub_snoc2 by lia. rewrite bow_app, bow_one_le. reflexivity.
Qed.

Lemma vstu32_zero : hvx_vstu_bytes 32 (hvx_vsplat 0) = zeros 32.
Proof.
  unfold hvx_vstu_bytes, hvx_vsplat.
  assert (LH : Zlength (hgen 128 (fun i => u32_byte 0 (i mod 4))) = 128) by (apply Zlength_hgen; lia).
  apply list_ext_Znth.
  - rewrite (Zlength_sublist 0 32 _ ltac:(split; [ lia | rewrite LH; lia ])). rewrite Zlength_zeros by lia. lia.
  - intros k Hk. rewrite (Zlength_sublist 0 32 _ ltac:(split; [ lia | rewrite LH; lia ])) in Hk.
    rewrite Znth_sublist by lia. rewrite Znth_hgen by lia. rewrite Znth_zeros by lia.
    unfold u32_byte. rewrite Z.shiftr_0_l. apply Z.land_0_l.
Qed.
