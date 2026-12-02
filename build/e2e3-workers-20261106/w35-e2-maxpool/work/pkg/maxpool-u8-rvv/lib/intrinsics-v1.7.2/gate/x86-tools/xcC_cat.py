#!/usr/bin/env python3
"""xcC_cat.py <out.v> <block.v>... : out = standard header + concatenation of the blocks (dev files)"""
import sys
HDR = """From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
Require X86Lib.X86Base. Require X86Lib.X86Lib. From X86Lib Require Import Xtac XFloat XLane.
Import ListNotations.
Local Open Scope Z_scope.

"""
out = HDR
for b in sys.argv[2:]:
    out += open(b).read() + '\n'
open(sys.argv[1], 'w').write(out)
