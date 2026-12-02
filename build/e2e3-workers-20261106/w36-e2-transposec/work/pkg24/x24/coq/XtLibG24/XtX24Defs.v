(* Definitions of the x24 SSSE3 4x4 transpose unit (E = 3, tile 4 x 4, 16-byte row loads).
   The byte stream of tile column jc, rows irow, irow+1, ...: byte t is byte (t mod 3) of the 3-byte element of row irow + t / 3.
   xt_cols: the segment [off, off+len) of that stream; xt_colok3: flag "the first len bytes of the register R are the segment [off, off+len)". *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtX86.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition xt_sx (IN : list Z) (is jc irow t : Z) : Z := Znth ((irow + t / 3) * is + 3 * jc + t mod 3) IN 0.

Definition xt_cols (IN : list Z) (is jc irow off len : Z) : list Z := xt_gen len (fun m => xt_sx IN is jc irow (off + m)).

Definition xt_colok3 (IN : list Z) (is jc irow off len : Z) (R : list Z) : Z :=
  if xt_lokb R then
    (if list_eq_dec Z.eq_dec (sublist 0 len (x86_store_bytes_u R 16)) (xt_cols IN is jc irow off len) then 1 else 0)
  else 0.

(* the 16-bit value stored by unaligned_store_u16(o, (uint16_t) _mm_extract_epi16(R, i)), and the byte stored by (uint8_t) _mm_cvtsi128_si32(_mm_bsrli_si128(R, 2)) *)
Definition xt_e2 (R : list Z) (i : Z) : list Z := le_bytes_u (unsigned_last_nbits (x86_mm_extract_epi16 R i) 16) 2.
Definition xt_s1 (R : list Z) : Z := unsigned_last_nbits (x86_mm_cvtsi128_si32 (x86_mm_bsrli_si128 R 2)) 8.

(* the six shuffle tables of the kernel (uint8_t, -1 = 255 is written as in the C initialiser) *)
Definition xt_pos0 : list Z := [0; 4; 8; 2; 6; 10; 1; 5; 9; 3; 7; 11; -1; -1; -1; -1].
Definition xt_pos1 : list Z := [4; 8; 12; 6; 10; 14; 5; 9; 13; 7; 11; 15; -1; -1; -1; -1].
Definition xt_pos2 : list Z := [12; -1; -1; 14; -1; -1; 13; -1; -1; 15; -1; -1; -1; -1; -1; -1].
Definition xt_pos3 : list Z := [-1; 0; 4; -1; 2; 6; -1; 1; 5; -1; 3; 7; -1; -1; -1; -1].
Definition xt_pos4 : list Z := [8; 12; -1; 10; 14; -1; 9; 13; -1; 11; 15; -1; -1; -1; -1; -1].
Definition xt_pos5 : list Z := [-1; -1; 0; -1; -1; 2; -1; -1; 1; -1; -1; 3; -1; -1; -1; -1].

Definition xt_one (v : Z) : list Z := [v].
