(* List-valued named functions of the x86 intrinsic contracts (contracts/avx.h): a vector is the list of its 64-bit words
   (little-endian bytes); each function is built from the lane functions of AvxModel.v.  Faithfulness evidence: contracts/difftest/avx. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From AvxL Require Import AvxModel.
Import ListNotations.
Open Scope Z_scope.

Definition av_zip2 (f : Z -> Z -> Z) (X Y : list Z) : list Z := map (fun p => f (fst p) (snd p)) (combine X Y).

Definition av_xor_l (X Y : list Z) : list Z := av_zip2 av_xor X Y.
Definition av_sub8_l (X Y : list Z) : list Z := av_zip2 av_sub8 X Y.
Definition av_subs8_l (X Y : list Z) : list Z := av_zip2 av_subs8 X Y.

Definition av_set1_l (v : Z) : list Z := repeat (av_set1_8 v) 4.

(* _mm256_shuffle_epi8 shuffles inside each 128-bit lane: words (0,1) and (2,3) are the table of lane 0 and lane 1 *)
Definition av_shuf256_l (X Y : list Z) : list Z :=
  [av_pshufb (Znth 0 X 0) (Znth 1 X 0) (Znth 0 Y 0); av_pshufb (Znth 0 X 0) (Znth 1 X 0) (Znth 1 Y 0);
   av_pshufb (Znth 2 X 0) (Znth 3 X 0) (Znth 2 Y 0); av_pshufb (Znth 2 X 0) (Znth 3 X 0) (Znth 3 Y 0)].
Definition av_shuf128_l (X Y : list Z) : list Z :=
  [av_pshufb (Znth 0 X 0) (Znth 1 X 0) (Znth 0 Y 0); av_pshufb (Znth 0 X 0) (Znth 1 X 0) (Znth 1 Y 0)].

Definition av_bcast_l (X : list Z) : list Z := [Znth 0 X 0; Znth 1 X 0; Znth 0 X 0; Znth 1 X 0].
Definition av_cast_l (X : list Z) : list Z := [Znth 0 X 0; Znth 1 X 0].
Definition av_unpackhi_l (X Y : list Z) : list Z := [Znth 1 X 0; Znth 1 Y 0].
Definition av_srli64_l (X : list Z) (n : Z) : list Z := map (fun w => av_srli64 w n) X.
Definition av_srli32_l (X : list Z) (n : Z) : list Z := map (fun w => av_srli32x2 w n) X.

Definition av_load16_l (L : list Z) : list Z := [av_ldw L 0; av_ldw L 8].
Definition av_load32_l (L : list Z) : list Z := [av_ldw L 0; av_ldw L 8; av_ldw L 16; av_ldw L 24].
Definition av_storel_l (X : list Z) : list Z := av_bytes (Znth 0 X 0).

(* list constructors used in proof annotations (loop invariants, asserts) only *)
Definition av_v2 (a b : Z) : list Z := [a; b].
Definition av_v4 (a b c d : Z) : list Z := [a; b; c; d].
