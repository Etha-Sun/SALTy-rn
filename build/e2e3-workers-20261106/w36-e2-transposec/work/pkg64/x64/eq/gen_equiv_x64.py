#!/usr/bin/env python3
"""gen_equiv_x64.py <vlen> <spec.c> <uavx.c> <urvv.c> <out.c>: equivalence unit = spec.c (verbatim, XT_N defined) +
declarations (no bodies) carrying the exact contract text of the two annotated kernel units."""
import re
import sys

vlen = int(sys.argv[1])
spec, uavx, urvv = (open(f).read() for f in sys.argv[2:5])


def decl(src, name):
    ms = list(re.finditer(r'(void %s\([^)]*\))\s*(?:XNN_OOB_READS)?\s*(/\*@ With.*?\*/)' % name, src, re.S))
    assert ms, name
    m = ms[-1]
    return m.group(1) + '\n' + m.group(2) + ';\n'


dA = decl(uavx, 'xnn_x64_transposec_ukernel__4x4_reuse_multi_avx')
dB = decl(urvv, 'xnn_x64_transposec_ukernel__vlx4_rvv')
pre = ('typedef unsigned long long size_t;\ntypedef unsigned char uint8_t;\ntypedef unsigned long long uint64_t;\n'
       '/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)\n               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z) */\n')
i = spec.index('/*@ Import Coq Require Import VektoSpec.Observation */')
body = spec[i:].replace('XT_N', str(vlen // 64))
open(sys.argv[5], 'w').write(pre + body.split('void equivalent(')[0] + '\n' + dA + '\n' + dB + '\nvoid equivalent(' + body.split('void equivalent(')[1])
