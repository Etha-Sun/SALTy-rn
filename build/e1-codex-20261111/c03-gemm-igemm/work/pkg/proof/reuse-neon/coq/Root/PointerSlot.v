From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import PointerRange.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
(* A transparent resource alias prevents premature syntactic cancellation in
   the frontend. It adds no resource and no semantic assumption. *)
Definition pointer_slot (p v:Z) : Assertion := p # Ptr |-> v.
Lemma pointer_slot_positive : forall p v, v<>0 ->
 (p # Ptr |-> v) |-- “ 0<v ” && pointer_slot p v.
Proof. intros;unfold pointer_slot;prop_apply (typed_pointer_range p v);entailer!;lia. Qed.
Lemma pointer_slot_restore : forall p v,
 pointer_slot p v |-- p # Ptr |-> v.
Proof. intros;unfold pointer_slot;entailer!. Qed.
Set Printing All.
Print Assumptions pointer_slot_positive.
Print Assumptions pointer_slot_restore.
