From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import IntLib Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
(* Pointer values in a typed C parameter slot already have the unsigned range.
   Nonzero therefore implies positivity without narrowing a public contract. *)
Lemma typed_pointer_range : forall slot value,
 (slot # Ptr |-> value) |-- “ 0 <= value <= Int64.max_unsigned ”.
Proof. intros; sep_apply store_ptr_store_uint64_64; apply store_uint64_range. Qed.
Lemma typed_nonnull_pointer_positive : forall slot value,
 “ value <> 0 ” && (slot # Ptr |-> value) |-- “ 0 < value ”.
Proof. intros; Intros; prop_apply (typed_pointer_range slot value); entailer!;lia. Qed.
Set Printing All.
Print Assumptions typed_pointer_range.
Print Assumptions typed_nonnull_pointer_positive.
