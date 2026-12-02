(* Tail (bh = 1 .. 15 rows) of the x8 unit: clamped row loads, the register states between the blocks bh&8 / bh&4 / bh&2 / bh&1,
   and the output chains of the four blocks.  Everything the unit's cut assertions mention is defined here. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From XtLib Require Import XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From XtLibG8 Require Import XtX8Net XtX8Chain XtX8ChainW XtX8Sh.
Import ListNotations.
Local Open Scope Z_scope.

(* row r of the tail: rows past the last one repeat the last row, row 15 is the undefined register U *)
Definition xt_LT (IN : list Z) (gb irow IS bh : Z) (U : list Z) (r : Z) : list Z :=
  if r <? 15 then xt_LD IN gb irow IS (xt_min r (bh - 1)) else U.

Definition xt_nwT (IN : list Z) (gb irow IS bh : Z) (U : list Z) (c : Z) : list Z :=
  xt_nw (xt_LT IN gb irow IS bh U 0) (xt_LT IN gb irow IS bh U 1) (xt_LT IN gb irow IS bh U 2) (xt_LT IN gb irow IS bh U 3) (xt_LT IN gb irow IS bh U 4) (xt_LT IN gb irow IS bh U 5) (xt_LT IN gb irow IS bh U 6) (xt_LT IN gb irow IS bh U 7) (xt_LT IN gb irow IS bh U 8) (xt_LT IN gb irow IS bh U 9) (xt_LT IN gb irow IS bh U 10) (xt_LT IN gb irow IS bh U 11) (xt_LT IN gb irow IS bh U 12) (xt_LT IN gb irow IS bh U 13) (xt_LT IN gb irow IS bh U 14) (xt_LT IN gb irow IS bh U 15) c.

(* register v0_c after the blocks bh & 8, bh & 4, bh & 2 (b8 = bh & 8 etc.) *)
Definition xt_R1 (b8 : Z) (V : list Z) : list Z := if b8 =? 0 then V else x86_mm_unpackhi_epi64 V V.
Definition xt_R2 (b8 b4 : Z) (V : list Z) : list Z := let R := xt_R1 b8 V in if b4 =? 0 then R else x86_mm_srli_epi64 R 32.
Definition xt_R3 (b8 b4 b2 : Z) (V : list Z) : list Z := let R := xt_R2 b8 b4 V in if b2 =? 0 then R else x86_mm_srli_epi32 R 16.

Definition xt_rg0 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (c : Z) : list Z := xt_nwT IN gb irow IS bh U c.
Definition xt_rg1 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (b8 c : Z) : list Z := xt_R1 b8 (xt_nwT IN gb irow IS bh U c).
Definition xt_rg2 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (b8 b4 c : Z) : list Z := xt_R2 b8 b4 (xt_nwT IN gb irow IS bh U c).
Definition xt_rg3 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (b8 b4 b2 c : Z) : list Z := xt_R3 b8 b4 b2 (xt_nwT IN gb irow IS bh U c).

(* what the stores of the four blocks write *)
Definition xt_D8 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (c : Z) : list Z := x86_store_bytes_u (xt_rg0 IN gb irow IS bh U c) 8.
Definition xt_D4 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (b8 c : Z) : list Z := le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 (xt_rg1 IN gb irow IS bh U b8 c)) 32) 4.
Definition xt_D2 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (b8 b4 c : Z) : list Z := le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 (xt_rg2 IN gb irow IS bh U b8 b4 c)) 16) 2.
Definition xt_D1 (IN : list Z) (gb irow IS bh : Z) (U : list Z) (b8 b4 b2 c : Z) : list Z := [unsigned_last_nbits (x86_mm_cvtsi128_si32 (xt_rg3 IN gb irow IS bh U b8 b4 b2 c)) 8].

(* the output after the first n stores of a block (g = group, columns 15, 14, ..); irow = BH - bh, the block starts at row irow + (rows done by the earlier blocks) *)
Definition xt_pcT8 (IN OLD : list Z) (BW BH IS OS g bh : Z) (U : list Z) (rem n : Z) : list Z :=
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) (BH - bh)) g OS (BH - bh) rem (fun c => xt_D8 IN (16 * g) (BH - bh) IS bh U c) (Z.to_nat n).
Definition xt_pcT4 (IN OLD : list Z) (BW BH IS OS g bh : Z) (U : list Z) (b8 rem n : Z) : list Z :=
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) (BH - bh + b8)) g OS (BH - bh + b8) rem (fun c => xt_D4 IN (16 * g) (BH - bh) IS bh U b8 c) (Z.to_nat n).
Definition xt_pcT2 (IN OLD : list Z) (BW BH IS OS g bh : Z) (U : list Z) (b8 b4 rem n : Z) : list Z :=
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) (BH - bh + b8 + b4)) g OS (BH - bh + b8 + b4) rem (fun c => xt_D2 IN (16 * g) (BH - bh) IS bh U b8 b4 c) (Z.to_nat n).
Definition xt_pcT1 (IN OLD : list Z) (BW BH IS OS g bh : Z) (U : list Z) (b8 b4 b2 rem n : Z) : list Z :=
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) (BH - bh + b8 + b4 + b2)) g OS (BH - bh + b8 + b4 + b2) rem (fun c => xt_D1 IN (16 * g) (BH - bh) IS bh U b8 b4 b2 c) (Z.to_nat n).

Lemma xt_nwT_unfold : forall IN gb irow IS bh U c, xt_nwT IN gb irow IS bh U c = xt_nw (xt_LD IN gb irow IS (xt_min 0 (bh - 1))) (xt_LD IN gb irow IS (xt_min 1 (bh - 1))) (xt_LD IN gb irow IS (xt_min 2 (bh - 1))) (xt_LD IN gb irow IS (xt_min 3 (bh - 1))) (xt_LD IN gb irow IS (xt_min 4 (bh - 1))) (xt_LD IN gb irow IS (xt_min 5 (bh - 1))) (xt_LD IN gb irow IS (xt_min 6 (bh - 1))) (xt_LD IN gb irow IS (xt_min 7 (bh - 1))) (xt_LD IN gb irow IS (xt_min 8 (bh - 1))) (xt_LD IN gb irow IS (xt_min 9 (bh - 1))) (xt_LD IN gb irow IS (xt_min 10 (bh - 1))) (xt_LD IN gb irow IS (xt_min 11 (bh - 1))) (xt_LD IN gb irow IS (xt_min 12 (bh - 1))) (xt_LD IN gb irow IS (xt_min 13 (bh - 1))) (xt_LD IN gb irow IS (xt_min 14 (bh - 1))) U c.
Proof. reflexivity. Qed.
