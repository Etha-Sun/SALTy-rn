(* Reference layout of the x8-packw x8c8 goi packer (g groups, nc rows, kc columns, kr = 8, nr = 8, sr = 1).
   One function [pack_ref] is the pointwise description of the packed buffer after the call; it is the single functional
   specification that the x86 source and both targets are proved against.
   Output buffer (length [total]): per group, per 8-row block: a 32-byte header (8 little-endian u32 bias words), then
   [kbc kc] small blocks of 64 bytes (small block kb, row r, byte j = w_r[kb * 8 + j], zero when kb * 8 + j >= kc; rows
   r >= rows_of (NC remainder) repeat the last valid row), then [extra] bytes that are never written.  The header words of
   rows r >= rows_of are not written when a bias is given (the bytes stay as they were: O0), and all 32 bytes are zero
   when there is no bias.  [total] excludes the trailing gap of the last block (it is never written). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Local Open Scope Z_scope.

Definition zgen (n : Z) (f : Z -> Z) : list Z := map (fun i => f (Z.of_nat i)) (seq 0 (Z.to_nat n)).

Definition nblk (nc : Z) : Z := (nc + 7) / 8.
Definition kbc (kc : Z) : Z := (kc + 7) / 8.
Definition pay (kc : Z) : Z := 32 + 64 * kbc kc.
Definition blk (kc extra : Z) : Z := pay kc + extra.
Definition total (g nc kc extra : Z) : Z := g * nblk nc * blk kc extra - extra.
Definition rows_of (nc nb : Z) : Z := Z.min 8 (nc - nb * 8).
Definition word_byte (w t : Z) : Z := (w / 2 ^ (8 * t)) mod 256.
Definition wbyte (X : list Z) (nc kc gg r k : Z) : Z := Znth ((gg * nc + r) * kc + k) X 0.

Definition out_byte (g nc kc extra : Z) (X : list Z) (B : option (list Z)) (O0 : list Z) (p : Z) : Z :=
  let q := p / blk kc extra in
  let o := p mod blk kc extra in
  let gg := q / nblk nc in
  let nb := q mod nblk nc in
  if o <? 32 then
    match B with
    | None => 0
    | Some Bl => if o / 4 <? rows_of nc nb then word_byte (Znth (gg * nc + nb * 8 + o / 4) Bl 0) (o mod 4) else Znth p O0 0
    end
  else if o <? pay kc then
    let o' := o - 32 in
    let kb := o' / 64 in
    let r := (o' mod 64) / 8 in
    let j := o' mod 8 in
    if kb * 8 + j <? kc then wbyte X nc kc gg (nb * 8 + Z.min r (rows_of nc nb - 1)) (kb * 8 + j) else 0
  else Znth p O0 0.

Definition pack_ref (g nc kc extra : Z) (X : list Z) (B : option (list Z)) (O0 : list Z) : list Z :=
  zgen (total g nc kc extra) (out_byte g nc kc extra X B O0).

Lemma zgen_length : forall n f, 0 <= n -> Zlength (zgen n f) = n.
Proof.
  intros. unfold zgen. rewrite Zlength_correct, map_length, seq_length. lia.
Qed.

Lemma pack_ref_length : forall g nc kc extra X B O0, 0 <= total g nc kc extra ->
  Zlength (pack_ref g nc kc extra X B O0) = total g nc kc extra.
Proof. intros. apply zgen_length. assumption. Qed.
