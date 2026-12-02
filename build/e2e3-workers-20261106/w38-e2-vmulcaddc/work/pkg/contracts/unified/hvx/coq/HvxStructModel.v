(* HvxLib.HvxStructModel -- QCP's predicate for an uninitialised local of the HVX register struct types
   (`HVX_Vector { unsigned char s[128]; }`, pair: 256 bytes).  Same text as the W06 model; the library owns it. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.

Definition UndefStructPredHVX_Vector (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "HVX_Vector" ->ₛ "s") 128.

Definition UndefStructPredHVX_VectorPair (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "HVX_VectorPair" ->ₛ "s") 256.

(* full |-- undef_full, for the "overwrite an initialised buffer" use of the undef-form store contracts
   (supervisor ruling 10).  It is QCP's own lemma; stated here for the byte array predicate. *)
Lemma uchar_full_to_undef_full : forall p n l, UCharArray.full p n l |-- UCharArray.undef_full p n.
Proof. intros. apply UCharArray.full_to_undef_full. Qed.

Lemma float_full_to_undef_full : forall p n l, FloatArray.full p n l |-- FloatArray.undef_full p n.
Proof. intros. apply FloatArray.full_to_undef_full. Qed.

Lemma int_full_to_undef_full : forall p n l, IntArray.full p n l |-- IntArray.undef_full p n.
Proof. intros. apply IntArray.full_to_undef_full. Qed.
