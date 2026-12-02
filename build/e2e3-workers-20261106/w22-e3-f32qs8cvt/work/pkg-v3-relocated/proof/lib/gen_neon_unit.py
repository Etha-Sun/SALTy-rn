#!/usr/bin/env python3
"""Deterministic generator of the annotated NEON unit of f32-qs8-vcvt.
usage: gen_neon_unit.py <out-dir> <unit.normalized.c>
Writes kernel.c = frontend.h.in + (rule-tool output with the pointer-form contract library and the annotations inserted).
The only additions to the tool output are comments (/*@ ... */) and the contract declarations of the out-parameter operations;
check.py asserts that removing them restores the tool output token for token."""
import os, re, sys

PKG = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
KERNEL = 'xnn_f32_qs8_vcvt_ukernel__neonv8_u32'

RES = """FloatArray::full(input@pre, k, sublist(0, k, A)) *
        FloatArray::full(input, (batch >> 2) + 4, sublist(k, (batch@pre >> 2) + 4, A)) *
        CharArray::full(output@pre, k, cvt_neon_list(zp, sc, sublist(0, k, A))) *
        CharArray::undef_full(output, batch >> 2) *
        UIntArray::full(vscale.s, 4, neon_dup_list(bits32(sc), 4)) *
        IntArray::full(voutput_zero_point.s, 8, neon_dup_list(zp, 8)) *
        store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp)"""

COMMON = """0 <= k && k == (batch@pre >> 2) - (batch >> 2) && batch % 4 == 0 && 4 * k == batch@pre - batch && batch@pre == 4 * (batch@pre >> 2) &&
        Zlength(A) == (batch@pre >> 2) + 4 && -32768 <= zp && zp <= 32767 && params == params@pre &&
        input == input@pre + k * sizeof(float) && output == output@pre + k &&
        0 <= input@pre && input@pre + 4 * ((batch@pre >> 2) + 4) <= 2 * 9223372036854775807 + 2"""

LOOP_INV = """  /*@ Inv exists k,
        %s && 0 <= batch &&
        %s */
""" % (COMMON, RES)

TAIL_ASSERT = """    /*@ Assert exists k b2 b1,
        %s && 4 <= batch && batch <= 28 && 0 <= b2 && b2 <= 1 && 0 <= b1 && b1 <= 1 &&
        b2 == ((batch >> 3) & 1) && b1 == ((batch >> 2) & 1) && (batch & 8) == 8 * b2 && (batch & 4) == 4 * b1 && (batch & (2 * sizeof(float))) == 8 * b2 && (batch & (1 * sizeof(float))) == 4 * b1 &&
        (((batch & (4 * sizeof(float))) == 0 && 2 * b2 + b1 <= (batch >> 2) && (batch >> 2) <= 2 * b2 + b1 && 1 <= (batch >> 2) && (batch >> 2) <= 3 && 8 * b2 + 4 * b1 <= batch && batch <= 8 * b2 + 4 * b1) ||
         ((batch & (4 * sizeof(float))) == 16 && 4 + 2 * b2 + b1 <= (batch >> 2) && (batch >> 2) <= 4 + 2 * b2 + b1 && 4 <= (batch >> 2) && (batch >> 2) <= 7 && 16 + 8 * b2 + 4 * b1 <= batch && batch <= 16 + 8 * b2 + 4 * b1)) &&
        %s */
""" % (COMMON, RES)


def read(p):
    with open(p) as f:
        return f.read()


def bridge_contract(bridge):
    b = read(bridge)
    m = re.search(r'void ' + KERNEL + r'\(.*?\)\n(/\*@ With.*?\*/);', b, re.S)
    if not m:
        raise SystemExit('neon contract not found in bridge.c')
    return m.group(1)


def once(text, anchor, ins, after=False):
    if os.environ.get('VEKTO_DIAG') and text.count(anchor) == 0:
        return text
    assert text.count(anchor) == 1, (anchor, text.count(anchor))
    return text.replace(anchor, anchor + ins if after else ins + anchor)


def kernel_text(normalized, contract, decls):
    t = read(normalized)
    t = once(t, 'void ' + KERNEL + '(\n', decls + '\n')
    t = once(t, '    const struct xnn_f32_qs8_cvt_params* params)\n', contract + '\n', after=True)
    t = once(t, '  for (; batch >= 32 * sizeof(float); batch -= 32 * sizeof(float)) {', LOOP_INV)
    t = once(t, '  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {', LOOP_INV)
    t = once(t, '    qcp_assert(batch >= 1 * sizeof(float));\n', TAIL_ASSERT)
    return t


def generate(out, normalized, pkg=PKG):
    os.makedirs(out, exist_ok=True)
    tpl = os.path.join(pkg, 'contracts', 'neon')
    contract = bridge_contract(os.path.join(pkg, 'proof', 'bridge', 'bridge.c'))
    text = read(os.path.join(tpl, 'frontend.h.in')) + kernel_text(normalized, contract, read(os.path.join(tpl, 'decls.h.in')))
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write(text)


if __name__ == '__main__':
    generate(sys.argv[1], sys.argv[2])
