#!/usr/bin/env python3
"""Assemble the spec unit of f32-qs8-vcvt: spec.c head (imports, Extern, typedefs, params struct) + strategy include +
callee contracts (proof/bridge/bridge.c, no bodies) + comparator (proof/bridge/compare.c) + spec.c::equivalent.
usage: gen_bridge_unit.py <spec.c> <bridge.c> <compare.c> <out.c>"""
import sys

spec, br, cmp_ = (open(a).read() for a in sys.argv[1:4])
out = sys.argv[4]
i = spec.index('\nint equivalent(')
head, tail = spec[:i], spec[i:]
k = head.index('typedef unsigned long long size_t;')
front = ('/*@ Extern Coq (FloatArray::undef_full : Z -> Z -> Assertion)\n'
         '               (UIntArray::full : Z -> Z -> list Z -> Assertion)\n'
         '               (UIntArray::undef_full : Z -> Z -> Assertion) */\n'
         '/*@ include strategies "cvt_array.strategies" */\n')
# callee contracts start at the first prototype of bridge.c; the typedef/struct lines of bridge.c are those of spec.c
j = br.index('void xnn_f32_qs8_vcvt_ukernel__rvv_u2v')
contracts = br[j:]
with open(out, 'w') as f:
    f.write(head[:k] + front + head[k:] + '\n' + contracts + '\n' + cmp_ + '\n' + tail)
