From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvbool16_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vbool16_t" ->ₛ "s")) 32.
Definition UndefStructPredvbool2_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vbool2_t" ->ₛ "s")) 256.
Definition UndefStructPredvbool32_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vbool32_t" ->ₛ "s")) 16.
Definition UndefStructPredvbool4_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vbool4_t" ->ₛ "s")) 128.
Definition UndefStructPredvbool8_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vbool8_t" ->ₛ "s")) 64.
Definition UndefStructPredvfloat32m1_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vfloat32m1_t" ->ₛ "s")) 16.
Definition UndefStructPredvfloat32m1x6_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vfloat32m1x6_t" ->ₛ "s")) 96.
Definition UndefStructPredvfloat32m2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vfloat32m2_t" ->ₛ "s")) 32.
Definition UndefStructPredvfloat32m4_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vfloat32m4_t" ->ₛ "s")) 64.
Definition UndefStructPredvfloat32m8_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vfloat32m8_t" ->ₛ "s")) 128.
Definition UndefStructPredvint16m1_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "vint16m1_t" ->ₛ "s")) 32.
Definition UndefStructPredvint16m2_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "vint16m2_t" ->ₛ "s")) 64.
Definition UndefStructPredvint16m4_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "vint16m4_t" ->ₛ "s")) 128.
Definition UndefStructPredvint16m8_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "vint16m8_t" ->ₛ "s")) 256.
Definition UndefStructPredvint32m1_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vint32m1_t" ->ₛ "s")) 16.
Definition UndefStructPredvint32m2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vint32m2_t" ->ₛ "s")) 32.
Definition UndefStructPredvint32m4_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vint32m4_t" ->ₛ "s")) 64.
Definition UndefStructPredvint32m8_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vint32m8_t" ->ₛ "s")) 128.
Definition UndefStructPredvint8m1_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vint8m1_t" ->ₛ "s")) 64.
Definition UndefStructPredvint8m2_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vint8m2_t" ->ₛ "s")) 128.
Definition UndefStructPredvint8m4_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vint8m4_t" ->ₛ "s")) 256.
Definition UndefStructPredvint8m8_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vint8m8_t" ->ₛ "s")) 512.
Definition UndefStructPredvint8mf2_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vint8mf2_t" ->ₛ "s")) 32.
Definition UndefStructPredvuint16m4_t (p:Z):Assertion :=
 UShortArray.undef_full (&(p # "vuint16m4_t" ->ₛ "s")) 128.
Definition UndefStructPredvuint32m1_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vuint32m1_t" ->ₛ "s")) 16.
Definition UndefStructPredvuint32m2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vuint32m2_t" ->ₛ "s")) 32.
Definition UndefStructPredvuint32m2x2_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vuint32m2x2_t" ->ₛ "s")) 64.
Definition UndefStructPredvuint32m2x3_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vuint32m2x3_t" ->ₛ "s")) 96.
Definition UndefStructPredvuint32m2x4_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vuint32m2x4_t" ->ₛ "s")) 128.
Definition UndefStructPredvuint32m8_t (p:Z):Assertion :=
 UIntArray.undef_full (&(p # "vuint32m8_t" ->ₛ "s")) 128.
Definition UndefStructPredvuint8m1_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vuint8m1_t" ->ₛ "s")) 64.
Definition UndefStructPredvuint8m2_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vuint8m2_t" ->ₛ "s")) 128.
Definition UndefStructPredvuint8m8_t (p:Z):Assertion :=
 UCharArray.undef_full (&(p # "vuint8m8_t" ->ₛ "s")) 512.
