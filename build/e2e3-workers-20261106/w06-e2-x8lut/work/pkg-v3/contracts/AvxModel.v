(* Named lane functions for the AVX/AVX2/SSE intrinsics used by x8-lut-avx2-u128.
   A vector is a tuple of 64-bit words (little-endian bytes); each function is defined byte-wise. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Open Scope Z_scope.

Definition wb (w i : Z) : Z := (w / 2 ^ (8 * i)) mod 256.

Definition pack8 (f : Z -> Z) : Z :=
  f 0 + 2^8 * f 1 + 2^16 * f 2 + 2^24 * f 3 + 2^32 * f 4 + 2^40 * f 5 + 2^48 * f 6 + 2^56 * f 7.

Definition s8 (x : Z) : Z := if x >=? 128 then x - 256 else x.
Definition subs8 (a b : Z) : Z := (Z.max (-128) (Z.min 127 (s8 a - s8 b))) mod 256.

Definition av_xor (a b : Z) : Z := Z.lxor a b.
Definition av_sub8 (a b : Z) : Z := pack8 (fun i => (wb a i - wb b i) mod 256).
Definition av_subs8 (a b : Z) : Z := pack8 (fun i => subs8 (wb a i) (wb b i)).
Definition av_set1_8 (v : Z) : Z := pack8 (fun _ => v mod 256).
Definition pshufb_tbl (lo hi k : Z) : Z := if k <? 8 then wb lo k else wb hi (k - 8).
Definition av_pshufb (lo hi b : Z) : Z :=
  pack8 (fun i => let bi := wb b i in if bi >=? 128 then 0 else pshufb_tbl lo hi (bi mod 16)).
Definition av_srli64 (a n : Z) : Z := a / 2 ^ n.
Definition av_srli32x2 (a n : Z) : Z := (a mod 2^32) / 2 ^ n + 2^32 * ((a / 2^32) / 2 ^ n).
Definition av_ext8 (lo hi imm : Z) : Z := if imm <? 8 then wb lo imm else wb hi (imm - 8).
Definition av_ldw (L : list Z) (i : Z) : Z := pack8 (fun k => Znth (i + k) L 0).
Definition av_bytes (w : Z) : list Z := map (wb w) [0;1;2;3;4;5;6;7].
Definition av_wbytes (ws : list Z) : list Z := flat_map av_bytes ws.
Definition av_w2 (x0 x1 : Z) : list Z := av_wbytes [x0; x1].
Definition av_w4 (x0 x1 x2 x3 : Z) : list Z := av_wbytes [x0; x1; x2; x3].
