#!/usr/bin/env python3
"""Deterministic generator of the annotated unit of the SSE u8 kernel of the f32-ibilinear package.

  gen_sse_unit.py <outdir>

Writes frontend.h, decls.h, Model.v and kernel.c. kernel.c = the tool-normalized kernel text (X-C form) with
(1) the kernel contract copied from proof/bridge/bridge.c, (2) the loop invariants of shim/x86/inv_*.in and the
`which implies` annotation of shim/x86/assert_tail.in inserted at fixed anchors; nothing else changes
(check.py compares tokens)."""
import os
import re
import sys

KERNEL = 'xnn_f32_ibilinear_ukernel__sse_u8'


def read(path):
    with open(path) as f:
        return f.read()


def bridge_contract(pkg):
    b = read(os.path.join(pkg, 'proof/bridge/bridge.c'))
    m = re.search(r'void ' + KERNEL + r'\(.*?\)\n(/\*@ With.*?\*/);', b, re.S)
    if not m:
        raise SystemExit('SSE kernel contract not found in bridge.c')
    return m.group(1)


def once(body, anchor, repl):
    if body.count(anchor) != 1:
        raise SystemExit('gen_sse_unit: anchor %r matched %d times (expected 1)' % (anchor, body.count(anchor)))
    return body.replace(anchor, repl)


def kernel_text(pkg):
    lowered = read(os.path.join(pkg, 'proof/lowered/x86/f32-ibilinear-sse-u8.normalized.c'))
    fn = lowered[lowered.index('void ' + KERNEL + '('):]
    brace = fn.index('{')
    sig, body = fn[:brace].rstrip(), fn[brace:]
    inner = read(os.path.join(pkg, 'shim/x86/inv_inner.in'))
    outer = read(os.path.join(pkg, 'shim/x86/inv_outer.in'))
    tail = read(os.path.join(pkg, 'shim/x86/assert_tail.in'))
    u8 = '    for (; c >= 8 * sizeof(float); c -= 8 * sizeof(float)) {\n'
    u4 = '    for (; c >= 4 * sizeof(float); c -= 4 * sizeof(float)) {\n'
    tl = '    if XNN_UNLIKELY(c != 0) {\n'
    wh = '  } while (output_pixels != 0);\n'
    body = once(body, u8, inner + u8)
    body = once(body, u4, inner + u4)
    body = once(body, tl, tail + tl)
    body = once(body, wh, '  }\n' + outer + '  while (output_pixels != 0);\n')
    return sig + '\n' + bridge_contract(pkg) + '\n' + body


def generate(out, pkg):
    pkg, out = str(pkg), str(out)
    os.makedirs(out, exist_ok=True)
    for name in ('frontend.h', 'decls.h', 'Model.v'):
        with open(os.path.join(out, name), 'w') as f:
            f.write(read(os.path.join(pkg, 'shim/x86', name)))
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write('#include "frontend.h"\n#include "decls.h"\n\n' + kernel_text(pkg) + '\n')


if __name__ == '__main__':
    generate(sys.argv[1], os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')))
