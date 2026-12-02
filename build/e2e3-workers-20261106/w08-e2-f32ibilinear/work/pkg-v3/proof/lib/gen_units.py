#!/usr/bin/env python3
"""Deterministic generator of the per-VLEN RVV annotated unit of the f32-ibilinear package.

  gen_units.py <vlen> <outdir>

Writes frontend.h, decls.h (the intrinsic contract library instantiated for the lane count), Model.v and kernel.c.
kernel.c = the tool-lowered kernel text with (1) the kernel contract copied from proof/bridge/bridge.c and
(2) the two loop invariants of shim/rvv/inv_*.in inserted; nothing else changes (check.py compares tokens)."""
import os
import re
import sys

KERNEL = 'xnn_f32_ibilinear_ukernel__rvv_u4v'
LANES = {128: 16, 256: 32, 512: 64}   # VLMAX of e32/m4


def read(path):
    with open(path) as f:
        return f.read()


def subst(text, vlen):
    return text.replace('@L@', str(LANES[vlen])).replace('@V@', str(vlen))


def bridge_contract(pkg):
    b = read(os.path.join(pkg, 'proof/bridge/bridge.c'))
    m = re.search(r'void ' + KERNEL + r'\(.*?\)\n(/\*@ With.*?\*/);', b, re.S)
    if not m:
        raise SystemExit('RVV kernel contract not found in bridge.c')
    return m.group(1)


def kernel_text(pkg):
    lowered = read(os.path.join(pkg, 'proof/lowered/rvv/f32-ibilinear-rvv-u4v.lowered.c'))
    fn = lowered[lowered.index('void ' + KERNEL + '('):]
    brace = fn.index('{')
    sig, body = fn[:brace].rstrip(), fn[brace:]
    inner = read(os.path.join(pkg, 'shim/rvv/inv_inner.in'))
    outer = read(os.path.join(pkg, 'shim/rvv/inv_outer.in'))
    a, b = '    } while (c != 0);\n', '  } while (output_pixels != 0);\n'
    assert body.count(a) == 1 and body.count(b) == 1, 'loop anchors not found in the lowered kernel'
    body = body.replace(a, '    }\n' + inner + '    while (c != 0);\n').replace(b, '  }\n' + outer + '  while (output_pixels != 0);\n')
    return sig + '\n' + bridge_contract(pkg) + '\n' + body


def generate(vlen, out, pkg):
    pkg, out = str(pkg), str(out)
    assert vlen in LANES
    os.makedirs(out, exist_ok=True)
    for name, template in (('frontend.h', 'frontend.h.in'), ('decls.h', 'decls.h.in'), ('Model.v', 'Model.v.in')):
        with open(os.path.join(out, name), 'w') as f:
            f.write(subst(read(os.path.join(pkg, 'shim/rvv', template)), vlen))
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write('#include "frontend.h"\n#include "decls.h"\n\n' + kernel_text(pkg) + '\n')


if __name__ == '__main__':
    generate(int(sys.argv[1]), sys.argv[2], os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')))
