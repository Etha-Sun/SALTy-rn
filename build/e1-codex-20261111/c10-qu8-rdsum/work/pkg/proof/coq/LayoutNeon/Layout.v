From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredfloat32x4_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "float32x4_t" ->ₛ "s")) 4.
Definition UndefStructPredfloat32x2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "float32x2_t" ->ₛ "s")) 2.
Definition UndefStructPredint32x4_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "int32x4_t" ->ₛ "s")) 4.
Definition UndefStructPreduint32x4_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "uint32x4_t" ->ₛ "s")) 4.
Definition UndefStructPredint32x2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "int32x2_t" ->ₛ "s")) 2.
Definition UndefStructPreduint16x8_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "uint16x8_t" ->ₛ "s")) 8.
Definition UndefStructPreduint32x2x2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "uint32x2x2_t" ->ₛ "s")) 4.
Definition UndefStructPreduint32x2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "uint32x2_t" ->ₛ "s")) 2.
Definition UndefStructPredint16x8_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "int16x8_t" ->ₛ "s")) 8.
Definition UndefStructPredint16x4_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "int16x4_t" ->ₛ "s")) 4.
Definition UndefStructPreduint16x4_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "uint16x4_t" ->ₛ "s")) 4.
Definition UndefStructPredint8x16_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "int8x16_t" ->ₛ "s")) 16.
Definition UndefStructPreduint8x16_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "uint8x16_t" ->ₛ "s")) 16.
Definition UndefStructPredint8x8_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "int8x8_t" ->ₛ "s")) 8.
Definition UndefStructPreduint8x8_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "uint8x8_t" ->ₛ "s")) 8.
Definition UndefStructPreduint8x16x4_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "uint8x16x4_t" ->ₛ "s")) 64.
