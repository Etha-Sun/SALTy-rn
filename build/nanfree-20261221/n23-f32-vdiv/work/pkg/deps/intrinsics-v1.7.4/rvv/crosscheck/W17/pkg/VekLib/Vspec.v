(* Shared functional vocabulary of the s8/u8 rmin/rmax/rminmax equivalence packages (reviewed with every spec.c).
   zmax/zmin: the lane operations; rmax_values/rmin_values init n l = max/min (init, l[0..n)) over integers. *)
From Coq Require Import ZArith List.
Open Scope Z_scope.

Definition zmax (a b : Z) : Z := Z.max a b.
Definition zmin (a b : Z) : Z := Z.min a b.

Fixpoint rmax_fold (acc : Z) (l : list Z) : Z :=
  match l with
  | nil => acc
  | x :: t => rmax_fold (zmax acc x) t
  end.

Fixpoint rmin_fold (acc : Z) (l : list Z) : Z :=
  match l with
  | nil => acc
  | x :: t => rmin_fold (zmin acc x) t
  end.

Definition rmax_values (init n : Z) (l : list Z) : Z := rmax_fold init (firstn (Z.to_nat n) l).
Definition rmin_values (init n : Z) (l : list Z) : Z := rmin_fold init (firstn (Z.to_nat n) l).

(* Opaque-to-QCP result flag used by the comparator's contract (QCP cannot unfold
   outputs_related, so the false branch of the comparison is discharged in Coq). *)
Definition returned_one (z : Z) : Prop := z = 1.
