(* HvxLib.HvxLemmas -- relations between the memory contracts (element form) and the byte form. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel HvxMem HvxViews.
From SimpleC.SL Require Import FloatLib.
Import ListNotations.
Local Open Scope Z_scope.

(* the float load is the byte image of the 32 elements idx .. idx+31 *)
Lemma hvx_load_f32_bytes : forall L idx, 0 <= idx -> idx + 32 <= Zlength L ->
  hvx_load_f32 L idx = bytes_of_f32 (sublist idx (idx + 32) L).
Proof.
  intros L idx H0 H1. unfold hvx_load_f32, bytes_of_f32.
  rewrite Zlength_sublist by lia. replace (idx + 32 - idx) with 32 by lia.
  f_equal. apply list_ext_Znth.
  - rewrite Zlength_hgen by lia. rewrite Zlength_map_Z. rewrite Zlength_sublist by lia. lia.
  - intros i Hi. rewrite Zlength_hgen in Hi by lia.
    rewrite Znth_hgen by lia.
    rewrite (Znth_map_in bits32 (sublist idx (idx + 32) L) i (of32 0)) by (rewrite Zlength_sublist by lia; lia).
    rewrite Znth_sublist by lia. f_equal. f_equal. lia.
Qed.

Lemma hvx_load_i32_bytes : forall L idx, 0 <= idx -> idx + 32 <= Zlength L ->
  hvx_load_i32 L idx = bytes_of_i32 (sublist idx (idx + 32) L).
Proof.
  intros L idx H0 H1. unfold hvx_load_i32, bytes_of_i32.
  rewrite Zlength_sublist by lia. replace (idx + 32 - idx) with 32 by lia.
  f_equal. apply list_ext_Znth.
  - rewrite Zlength_hgen by lia. rewrite Zlength_map_Z. rewrite Zlength_sublist by lia. lia.
  - intros i Hi. rewrite Zlength_hgen in Hi by lia.
    rewrite Znth_hgen by lia.
    rewrite (Znth_map_in (fun z => z mod M32) (sublist idx (idx + 32) L) i 0) by (rewrite Zlength_sublist by lia; lia).
    rewrite Znth_sublist by lia. f_equal. f_equal. lia.
Qed.

(* the aligned-access masking of the hardware: an HVX_Vector access at address a touches the block of a - a mod 128 *)
Lemma hvx_align_down_aligned : forall a, 0 <= a -> hvx_align_down a mod 128 = 0.
Proof. intros. unfold hvx_align_down. rewrite Zminus_mod_idemp_r. rewrite Z.sub_diag. reflexivity. Qed.

Lemma hvx_align_down_id : forall a, a mod 128 = 0 -> hvx_align_down a = a.
Proof. intros. unfold hvx_align_down. rewrite H. lia. Qed.

(* a full-width store/load pair is the identity (u8) *)
Lemma hvx_store_load_u8 : forall L idx, 0 <= idx -> idx + 128 <= Zlength L ->
  hvx_store_u8 (hvx_load_u8 L idx) = sublist idx (idx + 128) L.
Proof. intros. reflexivity. Qed.

(* the vstu of n bytes is a prefix; vstu of all 128 bytes is the whole store *)
Lemma hvx_vstu_bytes_full : forall V, Zlength V = 128 -> hvx_vstu_bytes 128 V = hvx_store_u8 V.
Proof. intros. unfold hvx_vstu_bytes, hvx_store_u8. apply sublist_self. lia. Qed.
