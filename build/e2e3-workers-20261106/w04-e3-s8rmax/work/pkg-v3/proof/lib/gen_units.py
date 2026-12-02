#!/usr/bin/env python3
"""Deterministic generator of the per-VLEN RVV annotated units (templates in shim/rvv/templates).
usage: gen_units.py <vlen> <outdir>
Writes frontend.h, decls.h, one shim unit per ptr-op/primitive, and kernel.c (the lowered kernel text is
copied verbatim; only comments are added)."""
import os, re, sys

WORK = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))  # package root
TPL = os.path.join(WORK, 'shim', 'rvv', 'templates')
LOWERED = os.path.join(WORK, 'proof', 'lowered', 'rvv-fixed', 's8-rmax-rvv-u8v.fixed.lowered.c')
BRIDGE = os.path.join(WORK, 'proof', 'bridge', 'bridge.c')
KERNEL = 'xnn_s8_rmax_ukernel__rvv_u8v'

FUNCS = [  # (template file, unit stem, function name)
    ('fn_qcp_assert.in', 'shim_assert', 'qcp_assert'),
    ('fn_vsetvl.in', 'shim_vsetvl', '__riscv_vsetvl_e8m8'),
    ('fn_copy.in', 'shim_copy', 'qcp_p_copy_vint8m8_t'),
    ('fn_vle8m8.in', 'shim_vle8m8', 'qcp_p_vle8_v_i8m8'),
    ('fn_vmax.in', 'shim_vmax', 'qcp_p_vmax_vv_i8m8_tu'),
    ('fn_vle8m1.in', 'shim_vle8m1', 'qcp_p_vle8_v_i8m1'),
    ('fn_vredmax.in', 'shim_vredmax', 'qcp_p_vredmax'),
    ('fn_vmvxs.in', 'shim_vmvxs', 'qcp_p_vmv_x_s_i8m1_i8'),
]

KERNEL_INV = """  /*@ Inv exists k V,
        k == batch@pre - batch && 0 <= batch && batch <= batch@pre &&
        input == input@pre + k && output == output@pre &&
        1 <= vlmax && vlmax <= @N@ && vlmax <= k && vl_room(@N@, batch, vlmax) &&
        Zlength(V) == @N@ && Zlength(A) == batch@pre && mx_inv(sublist(0, k, A), vlmax, V) &&
        CharArray::full(input@pre, k, sublist(0, k, A)) *
        CharArray::full(input, batch, sublist(k, batch@pre, A)) *
        store(output@pre, char, Init) *
        CharArray::full(vmax.s, @N@, V) */
"""


def subst(text, vlen):
    return text.replace('@N@', str(vlen)).replace('@N8@', str(vlen // 8))


def read(p):
    with open(p) as f:
        return f.read()


def split_fn(vlen, name):
    t = subst(read(os.path.join(TPL, name)), vlen)
    decl, body = t.split('//@@BODY\n')
    return decl.rstrip('\n'), body.rstrip('\n')


def bridge_contract():
    b = read(BRIDGE)
    m = re.search(r'void ' + KERNEL + r'\(size_t batch.*?\)\n(/\*@ With.*?\*/);', b, re.S)
    if not m:
        raise SystemExit('rvv contract not found in bridge.c')
    return m.group(1)


def kernel_text(vlen):
    src = read(LOWERED)
    i = src.index('void ' + KERNEL + '(')
    fn = src[i:]
    j = fn.index('{')
    sig, body = fn[:j].rstrip(), fn[j:]
    body = body.replace('  while (batch > 0) {', subst(KERNEL_INV, vlen) + '  while (batch > 0) {', 1)
    return sig + '\n' + bridge_contract() + '\n' + body


def generate(vlen, out, pkg):
    global WORK, TPL, LOWERED, BRIDGE
    WORK = str(pkg)
    TPL = os.path.join(WORK, 'shim', 'rvv', 'templates')
    LOWERED = os.path.join(WORK, 'proof', 'lowered', 'rvv-fixed', 's8-rmax-rvv-u8v.fixed.lowered.c')
    BRIDGE = os.path.join(WORK, 'proof', 'bridge', 'bridge.c')
    out = str(out)
    assert vlen in (128, 256, 512)
    os.makedirs(out, exist_ok=True)
    fe = subst(read(os.path.join(TPL, 'frontend.h.in')), vlen)
    with open(os.path.join(out, 'frontend.h'), 'w') as f:
        f.write(fe)
    decls = []
    for tpl, stem, fname in FUNCS:
        decl, body = split_fn(vlen, tpl)
        decls.append(decl + ';\n')
        with open(os.path.join(out, stem + '.c'), 'w') as f:
            f.write('#include "frontend.h"\n\n' + decl + '\n' + body + '\n')
    with open(os.path.join(out, 'decls.h'), 'w') as f:
        f.write('\n'.join(decls))
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write('#include "frontend.h"\n#include "decls.h"\n\n' + kernel_text(vlen) + '\n')


if __name__ == '__main__':
    generate(int(sys.argv[1]), sys.argv[2], WORK)
