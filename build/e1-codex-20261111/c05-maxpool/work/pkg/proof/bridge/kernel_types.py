"""QCP vector allocation views, reused from W22 Model.v.
These describe undefined local storage, not intrinsic operations/contracts.
"""
def rvv(vlen):
    assert vlen in [128,256,512]
    return '''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Definition UndefStructPredvfloat32m8_t (p:Z):Assertion :=
 UIntArray.undef_full &(p # "vfloat32m8_t" ->ₛ "s") '''+str(vlen//4)+'.\nPrint Assumptions UndefStructPredvfloat32m8_t.\n'

def neon():
    return '''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Definition UndefStructPredfloat32x4_t (p:Z):Assertion :=
 UIntArray.undef_full &(p # "float32x4_t" ->ₛ "s") 4.
Definition UndefStructPredfloat32x2_t (p:Z):Assertion :=
 UIntArray.undef_full &(p # "float32x2_t" ->ₛ "s") 2.
Print Assumptions UndefStructPredfloat32x4_t.
Print Assumptions UndefStructPredfloat32x2_t.
'''
