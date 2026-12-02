(* Model of the CvtNeon units: undefined-struct predicates of the NEON vector types
   (a vector is a struct with one array field "s"; the element type follows contracts/neon/include/arm_neon.h). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredfloat32x4_t (p : Z) : Assertion := UIntArray.undef_full &(p # "float32x4_t" ->ₛ "s") 4.
Definition UndefStructPredint32x4_t (p : Z) : Assertion := IntArray.undef_full &(p # "int32x4_t" ->ₛ "s") 4.
Definition UndefStructPredint16x4_t (p : Z) : Assertion := IntArray.undef_full &(p # "int16x4_t" ->ₛ "s") 4.
Definition UndefStructPredint16x8_t (p : Z) : Assertion := IntArray.undef_full &(p # "int16x8_t" ->ₛ "s") 8.
Definition UndefStructPredint8x8_t (p : Z) : Assertion := IntArray.undef_full &(p # "int8x8_t" ->ₛ "s") 8.
Definition UndefStructPredint8x16_t (p : Z) : Assertion := IntArray.undef_full &(p # "int8x16_t" ->ₛ "s") 16.
Definition UndefStructPreduint32x2_t (p : Z) : Assertion := UIntArray.undef_full &(p # "uint32x2_t" ->ₛ "s") 2.
Definition UndefStructPreduint16x4_t (p : Z) : Assertion := IntArray.undef_full &(p # "uint16x4_t" ->ₛ "s") 4.
