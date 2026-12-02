(* Model for the RmaxNeon units: undefined-struct predicate of the NEON vector type (four unsigned-int lanes). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredfloat32x4_t (p : Z) : Assertion :=
 (&(p # "float32x4_t" ->ₛ "s0")) # UInt |->_ **
 (&(p # "float32x4_t" ->ₛ "s1")) # UInt |->_ **
 (&(p # "float32x4_t" ->ₛ "s2")) # UInt |->_ **
 (&(p # "float32x4_t" ->ₛ "s3")) # UInt |->_.
