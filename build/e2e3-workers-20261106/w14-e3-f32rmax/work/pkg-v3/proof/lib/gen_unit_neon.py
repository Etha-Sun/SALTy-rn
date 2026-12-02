#!/usr/bin/env python3
"""Build the annotated QCP unit of the NEON f32-rmax kernel from the rule tool's output (X-C form).

usage: gen_unit_neon.py <unit.normalized.c> <package dir> <outdir>

Writes outdir/{frontend.h,decls.h,Model.v,kernel.c}.  kernel.c is the tool output with, only:
  - `//` comment lines dropped, `#include "frontend.h"` first, `#include "decls.h"` before the xnn_simd_f32_t typedef;
  - specification annotations (/*@ ... */) at fixed anchors (function contracts, loop invariants, `where` clauses).
No statement of the program is added, removed or reordered; every anchor must match exactly once (else stop).
`token_check` strips annotations and the two includes again and compares the C token stream with the tool output."""
import os
import re
import sys

U = 'unsigned int'
KERNEL = 'xnn_f32_rmax_ukernel__neon_u16_acc4'


def st4(p, vals):
    return ' * '.join('store(&(%s->s%d),%s,%s)' % (p, k, U, vals[k]) for k in range(4))


def undef4(p):
    return ' * '.join('undef_data_at(&(%s->s%d),%s)' % (p, k, U) for k in range(4))


def stv(var, lst):
    return ' * '.join('store(&(%s.s%d),%s,Znth(%d,%s,0))' % (var, k, U, k, lst) for k in range(4))


def pre(p):
    return p + '@pre'


X4 = ['x%d' % k for k in range(4)]
Y4 = ['y%d' % k for k in range(4)]
LANES = ['v%d' % k for k in range(4)]

QCP_ASSERT = '''/*@ Require c != 0 && emp
    Ensure emp */'''

WRAPPERS = {
    'xnn_max_f32': '''/*@ With (x0:Z) (x1:Z) (x2:Z) (x3:Z) (y0:Z) (y1:Z) (y2:Z) (y3:Z)
    Require %s * %s * %s
    Ensure %s * %s * %s */''' % (
        undef4('qcp_r'), st4('qcpp_a', X4), st4('qcpp_b', Y4),
        st4(pre('qcpp_a'), X4), st4(pre('qcpp_b'), Y4),
        st4(pre('qcp_r'), ['neon_fmax(x%d, y%d)' % (k, k) for k in range(4)])),
    'xnn_loadu_f32': '''/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 4 <= n && ptr == base + idx * sizeof(float) && FloatArray::full(base, n, L) * %s
    Ensure FloatArray::full(base, n, L) * %s */''' % (
        undef4('qcp_r'), st4(pre('qcp_r'), ['bits32(Znth(idx + %d, L, fz))' % k for k in range(4)])),
    'xnn_set1_f32': '''/*@ Require %s
    Ensure %s */''' % (undef4('qcp_r'), st4(pre('qcp_r'), ['bits32(v@pre)'] * 4)),
}

TAIL_CONTRACT = '''/*@ With (base:Z) (n:Z) (idx:Z) (L:list fp32) (v0:Z) (v1:Z) (v2:Z) (v3:Z) (M0:fp32)
    Require Zlength(L) == n && 0 <= num_elements && num_elements < 4 && 0 <= idx && idx + num_elements <= n &&
            input == base + idx * sizeof(float) &&
            FloatArray::full(base, n, L) * store(max, float, M0) * %s
    Ensure FloatArray::full(base, n, L) *
           store(max@pre, float, of32(tail_red(v0, v1, v2, v3, bitsl(L), idx, num_elements@pre))) * %s */''' % (
    st4('qcpp_vmax', LANES), st4(pre('qcpp_vmax'), LANES))

KERNEL_CONTRACT = '''/*@ With (X : list fp32) (Init : fp32)
    Require 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
            no_nan(Init) && no_nan_list(X, (batch >> 2)) && Zlength(X) == (batch >> 2) &&
            FloatArray::full(input, (batch >> 2), X) * store(output, float, Init)
    Ensure FloatArray::full(input@pre, (batch@pre >> 2), X) *
           store(output@pre, float, rmax_values(Init, (batch@pre >> 2), X)) */'''


def inv(step, mod, lanes, vs):
    li = ' && '.join('lane_inv4(bits32(Init), bitsl(X), ((batch@pre - batch) >> 2), %d, %d, V%d)' % (mod, o, k) for k, o in enumerate(lanes))
    return '''/*@ Inv exists V0 V1 V2 V3,
        0 <= batch && batch <= batch@pre && (batch@pre - batch) %% %d == 0 &&
        batch@pre %% 4 == 0 && input == input@pre + ((batch@pre - batch) >> 2) * sizeof(float) && output == output@pre &&
        %s &&
        no_nan(Init) && no_nan_list(X, (batch@pre >> 2)) && Zlength(X) == (batch@pre >> 2) &&
        FloatArray::full(input@pre, (batch@pre >> 2), X) * store(output@pre, float, Init) *
        %s * %s * %s * %s */''' % (step, li, stv('vmax0', 'V0'), stv('vmax1', 'V1'), stv('vmax2', 'V2'), stv('vmax3', 'V3'))


INV1 = inv(64, 16, [0, 4, 8, 12], None)


def inv2():
    return '''/*@ Inv exists V0 V1 V2 V3,
        0 <= batch && batch <= batch@pre && (batch@pre - batch) %% 16 == 0 &&
        batch@pre %% 4 == 0 && input == input@pre + ((batch@pre - batch) >> 2) * sizeof(float) && output == output@pre &&
        lane_inv4(bits32(Init), bitsl(X), ((batch@pre - batch) >> 2), 4, 0, V0) &&
        no_nan(Init) && no_nan_list(X, (batch@pre >> 2)) && Zlength(X) == (batch@pre >> 2) &&
        FloatArray::full(input@pre, (batch@pre >> 2), X) * store(output@pre, float, Init) *
        %s * %s * %s * %s */''' % (stv('vmax0', 'V0'), stv('vmax1', 'V1'), stv('vmax2', 'V2'), stv('vmax3', 'V3'))


def once(text, pat, repl, flags=0):
    n = len(re.findall(pat, text, flags))
    if n != 1:
        sys.exit('gen_unit_neon: anchor %r matched %d times (expected 1)' % (pat, n))
    return re.sub(pat, lambda m: repl(m), text, flags=flags)


def function_span(t, name):
    m = re.search(r'^(?:static inline )?(?:void|float)\s+%s\(' % re.escape(name), t, re.M)
    if not m:
        sys.exit('gen_unit_neon: function %s not found' % name)
    nxt = re.search(r'^(?:static |void |typedef |struct )', t[m.end():], re.M)
    end = m.end() + nxt.start() if nxt else len(t)
    return m.start(), end


def annotate_function(t, name, fn):
    a, b = function_span(t, name)
    return t[:a] + fn(t[a:b]) + t[b:]


def where(seg, call, clause):
    return once(seg, r'(\n\s*' + re.escape(call) + r')(;)', lambda m: m.group(1) + ' /*@ where ' + clause + ' */' + m.group(2))


def generate(norm, pkg, out):
    os.makedirs(out, exist_ok=True)
    for f in ('frontend.h', 'decls.h', 'Model.v'):
        open(os.path.join(out, f), 'w').write(open(os.path.join(pkg, 'contracts/neon', f)).read())
    t = open(norm).read()
    t = re.sub(r'^\s*//.*\n', '', t, flags=re.M)
    t = '#include "frontend.h"\n' + t
    t = once(t, r'(void qcp_assert\(int c\))(;)', lambda m: m.group(1) + '\n' + QCP_ASSERT + m.group(2))
    t = once(t, r'(typedef float32x4_t xnn_simd_f32_t;)', lambda m: '#include "decls.h"\n' + m.group(1))
    for name, c in WRAPPERS.items():
        def f(seg, c=c, name=name):
            m = re.search(r'\)(\s*\{)', seg)
            seg = seg[:m.start() + 1] + '\n' + c + seg[m.start() + 1:]
            if name == 'xnn_loadu_f32':
                seg = where(seg, 'qcpo_vld1q_f32(qcp_r, ptr)', 'base=base,n=n,idx=idx,L=L')
            if name == 'xnn_set1_f32':
                seg = where(seg, 'qcpo_vld1q_dup_f32(qcp_r, &v)', 'x=v')
            return seg
        t = annotate_function(t, name, f)

    def tail(seg):
        m = re.search(r'\)(\s*\{)', seg)
        seg = seg[:m.start() + 1] + '\n' + TAIL_CONTRACT + seg[m.start() + 1:]
        seg = where(seg, 'qcpo_vld1_f32(&vt, input)', 'base=base,n=n,idx=idx,L=L')
        seg = where(seg, 'qcpo_vld1_dup_f32(&vt, input)', 'base=base,n=n,idx=idx + (num_elements & 2),L=L')
        return seg
    t = annotate_function(t, 'load_tail_reduce_minmax_f32', tail)

    def kernel(seg):
        seg = once(seg, r'(params\))(\s*\{)', lambda m: m.group(1) + '\n' + KERNEL_CONTRACT + m.group(2))
        loops = list(re.finditer(r'(\n)([ \t]*for \(; batch >=)', seg))
        assert len(loops) == 2
        seg = seg[:loops[1].start()] + '\n  ' + inv2() + seg[loops[1].start():]
        seg = seg[:loops[0].start()] + '\n  ' + INV1 + seg[loops[0].start():]
        for k in range(4):
            seg = where(seg, 'xnn_loadu_f32(&vt%d, input + %d)' % (k, 4 * k),
                        'base=input@pre,n=(batch@pre >> 2),idx=((batch@pre - batch) >> 2) + %d,L=X' % (4 * k))
        seg = where(seg, 'xnn_loadu_f32(&vt, input)', 'base=input@pre,n=(batch@pre >> 2),idx=((batch@pre - batch) >> 2),L=X')
        seg = once(seg, r'(load_tail_reduce_minmax_f32\(\n\s*&output\[0\], &vmax0,\n\s*input, batch >> 2\n\s*\))(;)',
                   lambda m: m.group(1) + ' /*@ where base=input@pre,n=(batch@pre >> 2),idx=((batch@pre - batch) >> 2),L=X */' + m.group(2))
        return seg
    t = annotate_function(t, KERNEL, kernel)
    open(os.path.join(out, 'kernel.c'), 'w').write(t)


def c_tokens(text):
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
    text = re.sub(r'//.*', ' ', text)
    text = re.sub(r'^\s*#include.*$', ' ', text, flags=re.M)
    return re.findall(r'[A-Za-z_]\w*|\d+\.?\d*[fFuUlL]*|\S', text)


def token_check(norm, unit):
    return c_tokens(open(norm).read()) == c_tokens(open(unit).read())


if __name__ == '__main__':
    generate(*sys.argv[1:4])
    ok = token_check(sys.argv[1], os.path.join(sys.argv[3], 'kernel.c'))
    print('token check', 'OK' if ok else 'FAILED')
    sys.exit(0 if ok else 1)
