(* Opaque memory predicates that only the x86 unit needs (each one is the 32-bit-word array predicate under a name of its own: QCP binds the
   existential variables of a call/entailment to the first atom of the same predicate name, so the pieces of one array that play different
   roles must not share a name).  bpre/bpost: the bias array before/after the window that the remainder block reads;
   hdr_wr: the 32-bit words already written to the output bias header by the scalar copy loop. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PackwRef Require Import PackwRef PackwK.
Local Open Scope Z_scope.
Import Snaive_C_Rules64.
Local Open Scope sac.

Definition bpre (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.
Definition bpost (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.
Definition hdr_wr (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.

(* the weights are bytes (derived once at the entry of the kernel from the UChar array, then carried as a pure fact) *)
Definition wts_ok (X : list Z) : Prop := Forall (fun v => 0 <= v < 256) X.
