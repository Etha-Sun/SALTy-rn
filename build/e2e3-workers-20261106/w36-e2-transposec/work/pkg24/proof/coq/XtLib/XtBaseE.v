(* Geometry of the transpose family x8 / x16 / x24 / x64 (element size E bytes), generalising the x32-only XtBase of the
   w26 package (E = 4).  Only definitions that are independent of any kernel live here; the kernel-specific phase lemmas
   come later.  Memory is a list of bytes (Z in 0..255).  Strides are in bytes.

   Output byte k = j*os + r belongs to column j (output row j, the transposed input column j) at byte r of that row;
   it is part of the transpose iff j < bw and r / E < bh. *)
From Coq Require Import ZArith List Bool Lia.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* bytes of the output window / the logical input window *)
Definition xt_nout (E bw bh os : Z) : Z := (bw - 1) * os + E * bh.
Definition xt_nin_exact (E bw bh is : Z) : Z := (bh - 1) * is + E * bw.

(* input window readable by a kernel that loads whole tile rows in the last column group (XNN_OOB_READS):
   T = bytes read per row in that group; the rows before the last start at multiples of is. *)
Definition xt_nin_rows (bh is last_row_bytes : Z) : Z := (bh - 1) * is + last_row_bytes.
(* x16 SSE2 8x8, x8 SSE2 16x16: 16-byte row loads, groups of 16/E columns *)
Definition xt_last16 (E bw : Z) : Z := 16 * ((E * bw + 15) / 16).
(* x24 SSSE3 4x4: 16-byte row loads at byte offset 12 * (group index) *)
Definition xt_last24 (bw : Z) : Z := 12 * ((bw - 1) / 4) + 16.

(* decomposition of an output byte index *)
Definition xt_j (bw os k : Z) : Z := if bw =? 1 then 0 else k / os.
Definition xt_r (bw os k : Z) : Z := if bw =? 1 then k else k mod os.

Definition xt_cell (E bw bh os k : Z) : bool :=
  (xt_j bw os k <? bw) && (xt_r bw os k / E <? bh).

(* the XNNPACK asserts as 0/1 flags (opaque to QCP, see the w26 note on pure `||` in callee Require):
   x8 / x16 / x64:  block_width == 1 || os >= bh * E   (and symmetric for the input)
   x24:             os >= 3 * bh  and  is >= 3 * bw    (unconditional asserts) *)
Definition xt_strideok (E w h s : Z) : Z := if (w =? 1) || (E * h <=? s) then 1 else 0.
Definition xt_strideok_all (E w h s : Z) : Z := if E * h <=? s then 1 else 0.

Lemma xt_strideok_iff : forall E w h s, xt_strideok E w h s = 1 <-> (w = 1 \/ E * h <= s).
Proof.
  intros. unfold xt_strideok.
  destruct (Z.eqb_spec w 1); destruct (Z.leb_spec (E * h) s); simpl; split; intros; try lia; try discriminate.
Qed.

Lemma xt_strideok_all_iff : forall E w h s, xt_strideok_all E w h s = 1 <-> E * h <= s.
Proof.
  intros. unfold xt_strideok_all.
  destruct (Z.leb_spec (E * h) s); split; intros; try lia; try discriminate.
Qed.
