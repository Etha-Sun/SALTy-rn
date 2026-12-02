From Coq Require Import ZArith List Lia.
Import ListNotations.
Open Scope Z_scope.
Definition strict (a b : list Z) : Prop := a = b.
(* [VEKTO-R-候选]: separate from the strict main observation. *)
Definition tolerance1 (a b : list Z) : Prop := Forall2 (fun x y => Z.abs (x-y) <= 1) a b.
Example strict_rejects_tie : ~ strict [1] [2].
Proof. unfold strict. discriminate. Qed.
Example candidate_accepts_tie : tolerance1 [1] [2].
Proof. unfold tolerance1. constructor; [vm_compute; discriminate | constructor]. Qed.
Print Assumptions strict_rejects_tie.
Print Assumptions candidate_accepts_tie.
