(* Definitions for the x86 (SSE2 / SSSE3 / AVX) transpose units: column aliasing, round_down_po2, byte-column data. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From SimpleC.SL Require Export Mem SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* column c of the tile is written to its own output row if c < w (w = columns left), otherwise the pointer is aliased to column 0 *)
Definition xt_al (c w os : Z) : Z := if c <? w then c * os else 0.

(* round_down_po2 for the two powers used by the kernels *)
Definition xt_rd (n q : Z) : Z := n - n mod q.

(* byte data of one tile column (column index jc in the input, output row jc): rows irow .. irow+n-1, E = 2 *)
Definition xt_col (IN : list Z) (is jc irow n : Z) : list Z :=
  xt_gen (2 * n) (fun m => Znth ((irow + m / 2) * is + 2 * jc + m mod 2) IN 0).

(* a register value: four lanes, each a 32-bit pattern *)
Definition xt_lokb (R : list Z) : bool := (Zlength R =? 4) && forallb (fun x => (0 <=? x) && (x <? 4294967296)) R.

(* flag: R is a register value whose first 2n bytes are the data of column jc, rows irow .. irow+n-1 *)
Definition xt_colok (IN : list Z) (is jc irow n : Z) (R : list Z) : Z :=
  if xt_lokb R then
    (if list_eq_dec Z.eq_dec (sublist 0 (2 * n) (x86_store_bytes_u R 16)) (xt_col IN is jc irow n) then 1 else 0)
  else 0.

(* the value passed to unaligned_store_u32 / unaligned_store_u16: (uint32_t) / (uint16_t) of _mm_cvtsi128_si32(R); its bytes *)
Definition xt_s4 (R : list Z) : list Z := le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 R) 32) 4.
Definition xt_s2 (R : list Z) : list Z := le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 R) 16) 2.
