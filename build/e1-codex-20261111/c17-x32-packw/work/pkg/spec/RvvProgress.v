(* Functional states at the actual Bopt_fixed loop boundaries.  They retain
   every old option-valued output cell, including holes and extra_bytes. *)
From Coq Require Import ZArith List Bool.
From X32Packw Require Export MainModel.
From C17Packw Require Export InputArrayLoan OutputArrayLoan.
Local Open Scope Z_scope.


Definition c17_header (F:PWMap) (G:PWCall) (group tile:Z) (O:PWOutput) :=
  pw_header F (negb (Z.eqb (pw_bias G) 0))
    (Z.ltb (2*tile+1) (pw_channels G))
    (pw_tile_bias G group tile) (pw_tile_output G group tile) O.

Definition c17_pair_progress (F:PWMap) (G:PWCall) (O:PWOutput)
    (group tile i:Z) : PWOutput :=
  let old := pw_tile_state F G O group tile in
  let h := c17_header F G group tile old in
  let a := pw_tile_weight G group tile in
  pw_pair_run i F a (a+4*pw_depth G) (pw_tile_output G group tile+8) h.

Definition c17_odd_progress (F:PWMap) (G:PWCall) (O:PWOutput)
    (group tile i:Z) : PWOutput :=
  pw_odd_run i F (pw_tile_weight G group tile)
    (pw_tile_output G group tile+8)
    (c17_header F G group tile (pw_tile_state F G O group tile)).

Definition c17_four_progress (F:PWMap) (G:PWCall) (O:PWOutput)
    (group tile i:Z) : PWOutput :=
  let old := pw_tile_state F G O group tile in
  let h0 := c17_header F G group tile old in
  let h1 := c17_header F G group (tile+1) h0 in
  let a0 := pw_tile_weight G group tile in
  let a2 := pw_tile_weight G group (tile+1) in
  let p0 := pw_tile_output G group tile in
  let p1 := pw_tile_output G group (tile+1) in
  pw_pair_run i F a2 (a2+4*pw_depth G) (p1+8)
    (pw_pair_run i F a0 (a0+4*pw_depth G) (p0+8) h1).
