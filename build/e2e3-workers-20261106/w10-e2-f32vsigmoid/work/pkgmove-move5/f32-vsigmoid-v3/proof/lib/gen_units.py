#!/usr/bin/env python3
"""Deterministic generator of the per-VLEN annotated RVV unit for f32-vsigmoid.
usage: gen_units.py <vlen> <outdir> <lowered.c>
Writes frontend.h, decls.h and kernel.c.  The kernel text is the rule-tool output (comments aside);
the only additions are the kernel contract (copied from proof/bridge/bridge.c) and the loop invariant.
Scientific-notation float literals of the tool output (`d.ddde-6f`; QCP has no exponent syntax) are written in
positional decimal: the same real number (exact Decimal arithmetic, checked)."""
import os, re, sys
from decimal import Decimal

PKG = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
KERNEL = 'xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v'

KERNEL_INV = """  /*@ Inv exists k,
        k == (batch@pre >> 2) - batch && 1 <= k && 0 <= batch && batch < (batch@pre >> 2) && batch@pre % 4 == 0 &&
        Zlength(A) == (batch@pre >> 2) &&
        input == input@pre + k * sizeof(float) && output == output@pre + k * sizeof(float) &&
        FloatArray::full(input@pre, k, sublist(0, k, A)) *
        FloatArray::full(input, batch, sublist(k, (batch@pre >> 2), A)) *
        FloatArray::full(output@pre, k, sigm_rvv(sublist(0, k, A))) *
        FloatArray::undef_full(output, batch) */
"""


def read(p):
    with open(p) as f:
        return f.read()


def subst(t, vlen):
    return t.replace('@N@', str(vlen // 16)).replace('@V@', str(vlen))


def positional(m):
    d = Decimal(m.group(1) + 'e' + m.group(2))
    assert float(d) == float(m.group(1) + 'e' + m.group(2))
    txt = format(d, 'f')
    if '.' not in txt:
        txt += '.0'
    return txt + 'f'


def kernel_text(lowered, contract):
    src = read(lowered)
    i = src.index('void ' + KERNEL + '(')
    fn = src[i:]
    j = fn.index('{')
    sig, body = fn[:j].rstrip(), fn[j:]
    body = re.sub(r'(?<![\w.])(\d+\.\d+)e([+-]?\d+)f', positional, body)
    k = body.index('  } while (batch != 0);')
    body = body[:k] + '  }\n' + KERNEL_INV + '  while (batch != 0);' + body[k + len('  } while (batch != 0);'):]
    return sig + '\n' + contract + '\n' + body


def bridge_contract(bridge):
    b = read(bridge)
    m = re.search(r'void ' + KERNEL + r'\(.*?\)\n(/\*@ With.*?\*/);', b, re.S)
    if not m:
        raise SystemExit('rvv contract not found in bridge.c')
    return m.group(1)


def generate(vlen, out, lowered, pkg=PKG):
    assert vlen in (128, 256, 512)
    os.makedirs(out, exist_ok=True)
    tpl = os.path.join(pkg, 'contracts', 'rvv')
    with open(os.path.join(out, 'frontend.h'), 'w') as f:
        f.write(subst(read(os.path.join(tpl, 'frontend.h.in')), vlen))
    with open(os.path.join(out, 'decls.h'), 'w') as f:
        f.write(subst(read(os.path.join(tpl, 'decls.h.in')), vlen))
    contract = bridge_contract(os.path.join(pkg, 'proof', 'bridge', 'bridge.c'))
    head = '#include "frontend.h"\n#include "decls.h"\n\n'
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write(head + kernel_text(lowered, contract) + '\n')


if __name__ == '__main__':
    generate(int(sys.argv[1]), sys.argv[2], sys.argv[3])
