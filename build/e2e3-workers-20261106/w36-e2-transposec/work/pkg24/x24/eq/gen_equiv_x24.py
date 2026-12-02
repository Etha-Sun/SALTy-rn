#!/usr/bin/env python3
"""gen_equiv_x24.py <vlen> <spec.c> <usse2.c> <urvv.c> <out.c>: equivalence unit = spec.c (verbatim, XT_N defined) +
declarations (no bodies) carrying the exact contract text of the two annotated kernel units."""
import re
import sys

vlen = int(sys.argv[1])
spec, usse, urvv = (open(f).read() for f in sys.argv[2:5])


def decl(src, name):
    ms = list(re.finditer(r'(void %s\([^)]*\))\s*(?:XNN_OOB_READS)?\s*(/\*@ With.*?\*/)' % name, src, re.S))
    assert ms, name
    m = ms[-1]
    return m.group(1) + '\n' + m.group(2) + ';\n'


dA = decl(usse, 'xnn_x24_transposec_ukernel__4x4_ssse3')
dB = decl(urvv, 'xnn_x24_transposec_ukernel__vlx1_rvv')
pre = ('typedef unsigned long long size_t;\ntypedef unsigned char uint8_t;\n'
       '/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)\n               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z) */\n')
i = spec.index('/*@ Import Coq Require Import VektoSpec.Observation */')
body = spec[i:].replace('XT_N', str(vlen // 8))
eqbody = body.split('void equivalent(')[1]
# proof annotation (comment only): after the SSE2 call the input window is split into the prefix read by the RVV target and the rest
NINR = 'xt_nin_rows(BH, IS, 3 * BW)'
NIN16 = 'xt_nin_rows(BH, IS, xt_last24(BW))'
NOUT = 'xt_nout(3, BW, BH, OS)'
cut = ('  /*@ Assert input == PI && output_a == PA && output_b == PB && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH && '
       '1 <= BW && 1 <= BH && xt_strideok_all(3, BW, BH, OS) == 1 && xt_strideok_all(3, BH, BW, IS) == 1 && vsl_ok(@V@, vf) && 0 <= PI && PI + @N16@ <= 18446744073709551615 && @N16@ <= 9223372036854775807 && '
       '0 <= PA && PA + @NO@ <= 18446744073709551615 && 0 <= PB && PB + @NO@ <= 18446744073709551615 && @NR@ <= @N16@ && 0 <= @NR@ && Zlength(IN) == @N16@ && Zlength(OLD1) == @NO@ && Zlength(OLD2) == @NO@ && 0 <= IS && 0 <= OS && '
       'UCharArray::full(PI, @NR@, sublist(0, @NR@, IN)) * UCharArray::full(PI + @NR@, @N16@ - @NR@, sublist(@NR@, @N16@, IN)) * '
       'UCharArray::full(PA, @NO@, xt_result(3, IN, OLD1, BW, BH, IS, OS)) * UCharArray::full(PB, @NO@, OLD2) */\n')
cut = cut.replace('@V@', str(vlen // 8)).replace('@N16@', NIN16).replace('@NR@', NINR).replace('@NO@', NOUT)
parts = eqbody.split('  xnn_x24_transposec_ukernel__vlx1_rvv(')
eqbody = parts[0] + cut + '  xnn_x24_transposec_ukernel__vlx1_rvv(' + parts[1]
open(sys.argv[5], 'w').write(pre + body.split('void equivalent(')[0] + '\n' + dA + '\n' + dB + '\nvoid equivalent(' + eqbody)
