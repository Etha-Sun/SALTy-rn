"""Deterministic generator of the per-VLEN annotated RVV kernel unit (frontend.h, decls.h, kernel.c) from the
shared RVV contract library, the lowered kernel, and the bridge contract."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

LIB = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def subst(text, vlen):
    return text.replace('@N@', str(vlen)).replace('@N8@', str(vlen // 8))


def read(p):
    with open(p) as f:
        return f.read()


def kernel_text(k, vlen, lowered_path, bridge_c):
    src = read(lowered_path)
    i = src.index('void ' + k.rvv_fn + '(')
    fn = src[i:]
    j = fn.index('{')
    sig, body = fn[:j].rstrip(), fn[j:]
    marker = '  while (batch > 0) {'
    assert body.count(marker) == 1
    body = body.replace(marker, k.rvv_inv(vlen) + marker, 1)
    m = re.search(r'void ' + k.rvv_fn + r'\(.*?\)\s*(/\*@ With.*?\*/)\s*;', bridge_c, re.S)
    assert m, 'rvv contract not found in bridge.c'
    return sig + '\n' + m.group(1) + '\n' + body


def generate(k, vlen, out, pkg, lowered=None):
    assert vlen in (128, 256, 512)
    os.makedirs(out, exist_ok=True)
    pre = '#define VEK_U8\n' if k.ty['U'] else ''
    fe = pre + subst(read(os.path.join(LIB, 'contracts/rvv/frontend.h.in')), vlen)
    de = subst(read(os.path.join(LIB, 'contracts/rvv/decls.h.in')), vlen)
    with open(os.path.join(out, 'frontend.h'), 'w') as f:
        f.write(fe)
    with open(os.path.join(out, 'decls.h'), 'w') as f:
        f.write(de)
    lowered = lowered or os.path.join(pkg, 'proof/lowered/rvv-tu', '%s-rvv-u8v.tu.lowered.c' % k.key)
    bridge_c = read(os.path.join(pkg, 'proof/bridge/bridge.c'))
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write('#include "frontend.h"\n#include "decls.h"\n\n' + kernel_text(k, vlen, lowered, bridge_c) + '\n')
