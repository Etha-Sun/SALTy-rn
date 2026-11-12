(* VektoRvv.RvvArray -- supervisor ruling 10: the store contracts consume undef_full(p, vl); the lemma full |-- undef_full lets callers
   whose output buffer holds an initialised value ("overwrite", W07/W08 style) use them.  These are QCP's own lemmas, restated per
   array module used by the library so that the dependency is explicit and checked. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma full_to_undef_char : forall x n l, CharArray.full x n l |-- CharArray.undef_full x n.
Proof. intros. apply CharArray.full_to_undef_full. Qed.
Lemma full_to_undef_uchar : forall x n l, UCharArray.full x n l |-- UCharArray.undef_full x n.
Proof. intros. apply UCharArray.full_to_undef_full. Qed.
Lemma full_to_undef_ushort : forall x n l, UShortArray.full x n l |-- UShortArray.undef_full x n.
Proof. intros. apply UShortArray.full_to_undef_full. Qed.
Lemma full_to_undef_uint : forall x n l, UIntArray.full x n l |-- UIntArray.undef_full x n.
Proof. intros. apply UIntArray.full_to_undef_full. Qed.
Lemma full_to_undef_float : forall x n l, FloatArray.full x n l |-- FloatArray.undef_full x n.
Proof. intros. apply FloatArray.full_to_undef_full. Qed.
