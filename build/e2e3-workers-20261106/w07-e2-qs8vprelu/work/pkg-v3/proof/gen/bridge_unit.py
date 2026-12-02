#!/usr/bin/env python3
"""Assemble the bridge unit: spec.c head + strategy front-end + callee contracts (bridge.c) + comparator (compare.c) + spec.c::equivalent.
usage: bridge_unit.py <spec.c> <bridge.c> <compare.c> <out.c>"""
import sys

spec, br, cmp_, out = (open(a).read() if i < 3 else a for i, a in enumerate(sys.argv[1:5]))
i = spec.index("\nint equivalent(")
head, tail = spec[:i], spec[i:]
k = head.index("typedef unsigned long long size_t;")
front = ('/*@ Import Coq Require Import PreluSpec.AvxChar */\n'
         '/*@ Extern Coq (int8_list : list Z -> Prop) */\n'
         '/*@ include strategies "avx_char.strategies" */\n')
drop = lambda t: "\n".join(l for l in t.split("\n") if not l.startswith("/*@ Import"))
open(sys.argv[4], "w").write(head[:k] + front + head[k:] + "\n" + drop(br) + "\n" + cmp_ + "\n" + tail)
