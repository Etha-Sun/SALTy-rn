(* Shared functional specification of s8-rmax (both kernels, units, and the bridge import it).
   rmax_values init n l = max (init, l[0..n)) over int8 values represented as Z. *)
From Coq Require Import ZArith List.
Open Scope Z_scope.

Definition zmax (a b : Z) : Z := Z.max a b.

Fixpoint rmax_fold (acc : Z) (l : list Z) : Z :=
  match l with
  | nil => acc
  | x :: t => rmax_fold (zmax acc x) t
  end.

Definition rmax_values (init n : Z) (l : list Z) : Z :=
  rmax_fold init (firstn (Z.to_nat n) l).

(* Opaque-to-QCP result flag used by the comparator's contract (QCP cannot unfold
   outputs_related, so the false branch of the comparison is discharged in Coq). *)
Definition returned_one (z : Z) : Prop := z = 1.
