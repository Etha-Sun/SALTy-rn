(* Definitions shared by the x16 packages (names used in the annotations / contracts of the units).
   Memory is a list of bytes; a store is a functional update; every list is built pointwise (xt_gen). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_gen (n : Z) (f : Z -> Z) : list Z :=
  map (fun m => f (Z.of_nat m)) (seq 0 (Z.to_nat n)).

Definition xt_put (L : list Z) (i : Z) (V : list Z) : list Z :=
  xt_gen (Zlength L) (fun k => if (i <=? k) && (k <? i + Zlength V) then Znth (k - i) V 0 else Znth k L 0).

Definition xt_bytesb (L : list Z) : bool := forallb (fun a => (0 <=? a) && (a <? 256)) L.
Definition xt_bytes (L : list Z) : Z := if xt_bytesb L then 1 else 0.

Definition xt_doz (a b : Z) : Z := if b <? a then a - b else 0.
Definition xt_min (a b : Z) : Z := if b <? a then b else a.

(* cells already written: columns < jm, and columns jm .. jm+W-1 for rows < ir *)
Definition xt_done (W jm ir j i : Z) : bool := (j <? jm) || ((j <? jm + W) && (i <? ir)).

Definition xt_part (E W : Z) (IN OLD : list Z) (bw bh is os jm ir : Z) : list Z :=
  xt_gen (Zlength OLD) (fun k =>
    let j := xt_j bw os k in
    let r := xt_r bw os k in
    let i := r / E in
    let c := r mod E in
    if (j <? bw) && (i <? bh) && xt_done W jm ir j i then Znth (i * is + E * j + c) IN 0 else Znth k OLD 0).

Definition xt_result (E : Z) (IN OLD : list Z) (bw bh is os : Z) : list Z :=
  xt_part E 1 IN OLD bw bh is os bw 0.
