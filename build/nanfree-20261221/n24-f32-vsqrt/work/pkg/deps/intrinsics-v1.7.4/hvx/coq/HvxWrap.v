(* HvxLib.HvxWrap -- v1.7.1 additions to the unified HVX model: the two helper functions used by the contracts of the XNNPACK HVX SIMD
   wrappers (src/xnnpack/simd/s8-hvx.h and u8-hvx.h: the tail-safe load and the tail store).  A separate file; every older Coq file is unchanged.
   Definitions and lemmas only; no hypotheses.  Faithfulness of the functions to the real wrapper bodies is differential-test evidence
   (hvx/difftest/run_wrap_difftest.py executes the ORIGINAL header functions under qemu-hexagon), not a proof. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel HvxViews HvxExt.
Import ListNotations.
Local Open Scope Z_scope.

(* the n cells [idx, idx + n) of an element array (the bytes memcpy copies in the tail-safe load) *)
Definition hvx_win (L : list Z) (idx n : Z) : list Z := sublist idx (idx + n) L.

(* xnn_store_tail_s8 writes int8_t cells: the signed view of the bytes written by Q6_V_vstu_variable *)
Definition hvx_vstu_bytes_s (n : Z) (V : list Z) : list Z := map hvx_s8 (hvx_vstu_bytes n V).

Lemma Zlength_hvx_win : forall L idx n, 0 <= idx -> 0 <= n -> idx + n <= Zlength L -> Zlength (hvx_win L idx n) = n.
Proof. intros. unfold hvx_win. rewrite Zlength_sublist by lia. lia. Qed.

Lemma Zlength_hvx_vstu_bytes_s : forall n V, 0 <= n -> n <= Zlength V -> Zlength (hvx_vstu_bytes_s n V) = n.
Proof.
  intros. unfold hvx_vstu_bytes_s, hvx_vstu_bytes. rewrite Zlength_map_Z, Zlength_sublist0 by lia. reflexivity.
Qed.

(* the window of the tail-safe load has 128 cells: n defined ones followed by 128 - n undefined ones *)
Lemma Zlength_tail_safe_window : forall L idx n, 0 <= idx -> 0 <= n -> n <= 128 -> idx + n <= Zlength L ->
  Zlength (hvx_some_pre (hvx_win L idx n) (128 - n)) = 128.
Proof.
  intros. rewrite Zlength_hvx_some_pre by lia. rewrite Zlength_hvx_win by lia. lia.
Qed.
