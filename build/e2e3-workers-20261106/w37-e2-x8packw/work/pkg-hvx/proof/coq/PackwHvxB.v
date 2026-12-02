(* pure side condition carried through the HVX K helper: every weight byte is in [0,256) *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Local Open Scope Z_scope.
Definition bytes_ok (X : list Z) : Prop := Forall (fun v => 0 <= v < 256) X.
