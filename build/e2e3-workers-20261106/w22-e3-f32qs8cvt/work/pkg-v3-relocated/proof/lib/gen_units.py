#!/usr/bin/env python3
"""Deterministic generator of the per-VLEN annotated RVV unit of f32-qs8-vcvt.
usage: gen_units.py <vlen> <outdir> <lowered.c>
Writes frontend.h, decls.h and kernel.c.  The kernel text is the rule-tool output (comments aside); the only additions
are the kernel contract (copied from proof/bridge/bridge.c) and the loop invariant."""
import os, re, sys

PKG = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
KERNEL = 'xnn_f32_qs8_vcvt_ukernel__rvv_u2v'

KERNEL_INV = """  /*@ Inv exists k,
        k == (batch@pre >> 2) - batch && 0 <= k && 0 <= batch && batch <= (batch@pre >> 2) && batch@pre % 4 == 0 &&
        Zlength(A) == (batch@pre >> 2) && -32768 <= zp && zp <= 32767 && params == params@pre &&
        fbits_eq(scale, sc) && fbits_eq(output_min_less_zero_point, Z_to_fp32(-128 - zp)) &&
        fbits_eq(output_max_less_zero_point, Z_to_fp32(127 - zp)) && output_zero_point == zp &&
        input == input@pre + k * sizeof(float) && output == output@pre + k &&
        FloatArray::full(input@pre, k, sublist(0, k, A)) *
        FloatArray::full(input, batch, sublist(k, (batch@pre >> 2), A)) *
        CharArray::full(output@pre, k, cvt_rvv_list(zp, sc, sublist(0, k, A))) *
        CharArray::undef_full(output, batch) *
        store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp) */
"""


def read(p):
    with open(p) as f:
        return f.read()


def subst(t, vlen):
    return t.replace('@N@', str(vlen // 16)).replace('@V@', str(vlen))


def kernel_text(lowered, contract):
    src = read(lowered)
    i = src.index('void ' + KERNEL + '(')
    fn = src[i:]
    j = fn.index('{')
    sig, body = fn[:j].rstrip(), fn[j:]
    anchor = '  for (; batch > 0; ) {'
    assert body.count(anchor) == 1
    body = body.replace(anchor, KERNEL_INV + '  for (; batch > 0; ) {')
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
