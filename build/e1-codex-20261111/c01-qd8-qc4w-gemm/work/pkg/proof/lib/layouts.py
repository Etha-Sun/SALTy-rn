"""Undefined register predicates derived from the pinned canonical type declarations.
This module defines representation predicates, never intrinsic contracts.
"""
import re

def coq_layouts(header):
    types=re.findall(r'typedef struct (\w+)\s*\{\s*(unsigned char|unsigned short|unsigned int) s\[(\d+)\];\s*\}\s*\1;',header)
    assert types
    s='''From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
'''
    modules={'unsigned char':'UCharArray','unsigned short':'UShortArray','unsigned int':'UIntArray'}
    for ty,cell,n in types:
        s+='Definition UndefStructPred%s (p : Z) : Assertion :=\n  %s.undef_full &(p # "%s" ->ₛ "s") %s.\n'%(ty,modules[cell],ty,n)
    return s
