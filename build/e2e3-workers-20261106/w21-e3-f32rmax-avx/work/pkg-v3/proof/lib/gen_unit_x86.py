#!/usr/bin/env python3
"""Build the annotated QCP unit of the AVX f32-rmax kernel from the rule tool's output (X-C form).

usage: gen_unit_x86.py <unit.normalized.c> <package dir> <outdir> [--only f1,f2,...]

Writes outdir/{frontend.h,decls.h,Model.v,kernel.c}.  kernel.c is the tool output with, only:
  - `//` comment lines dropped, `#include "frontend.h"` first, `#include "decls.h"` before the xnn_simd_f32_t typedef;
  - specification annotations (/*@ ... */) at fixed anchors (function contracts, loop invariants, `where` clauses).
No statement of the program is added, removed or reordered; every anchor must match exactly once (else stop).
`token_check` strips annotations and the two includes again and compares the C token stream with the tool output.
`--only` (development only, never used by check.py) drops the functions that are not listed."""
import os
import re
import sys

KERNEL = 'xnn_f32_rmax_ukernel__avx_u32_acc4'

QCP_ASSERT = '''/*@ Require condition != 0 && emp
    Ensure emp */'''


def U(p, n=8):
    return 'UIntArray::full(%s->s, %d, ' % (p, n)


WRAPPERS = {
    'xnn_max_f32': '''/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::full(qcpp_a->s, 8, X) * UIntArray::full(qcpp_b->s, 8, Y) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(qcpp_a@pre->s, 8, X) * UIntArray::full(qcpp_b@pre->s, 8, Y) *
           UIntArray::full(qcp_r@pre->s, 8, avx_max256_list(X, Y)) */''',
    'xnn_loadu_f32': '''/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 8 <= n && ptr == base + idx * sizeof(float) &&
            FloatArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure FloatArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 8, avx_loadu_ps_list(L, idx)) */''',
    'xnn_set1_f32': '''/*@ Require UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(qcp_r@pre->s, 8, avx_set1_list(v@pre)) */''',
    'xnn_reduce_max_f32': '''/*@ With (V : list Z)
    Require Zlength(V) == 8 && UIntArray::full(qcpp_a->s, 8, V)
    Ensure bits32(__return) == avx_reduce_list(V) && UIntArray::full(qcpp_a@pre->s, 8, V) */''',
}

TAIL_CONTRACT = '''/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32) (V : list Z) (M0 : fp32)
    Require Zlength(L) == n && Zlength(V) == 8 && 0 <= num_elements && num_elements < 8 && 0 <= idx && idx + num_elements <= n &&
            input == base + idx * sizeof(float) &&
            FloatArray::full(base, n, L) * store(max, float, M0) * UIntArray::full(qcpp_vmax->s, 8, V)
    Ensure FloatArray::full(base, n, L) *
           store(max@pre, float, of32(avx_tail_red(V, L, idx, num_elements@pre))) *
           UIntArray::full(qcpp_vmax@pre->s, 8, V) */'''

TAIL_INV = '''/*@ Inv exists kk,
        0 <= num_elements && 0 <= kk && kk == num_elements@pre - num_elements && num_elements@pre < 8 && Zlength(V) == 8 && Zlength(L) == n &&
        0 <= idx && idx + num_elements@pre <= n && input == base + (idx + kk) * sizeof(float) &&
        max == max@pre && qcpp_vmax == qcpp_vmax@pre &&
        FloatArray::full(base, idx + kk, sublist(0, idx + kk, L)) *
        FloatArray::full(input, n - idx - kk, sublist(idx + kk, n, L)) *
        store(max, float, M0) * UIntArray::full(vmax.s, 8, avx_tail_vec(V, L, idx, kk)) *
        UIntArray::full(qcpp_vmax->s, 8, V) */'''

KERNEL_CONTRACT = '''/*@ With (X : list fp32) (Init : fp32)
    Require 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
            no_nan(Init) && no_nan_list(X, (batch >> 2)) && Zlength(X) == (batch >> 2) &&
            FloatArray::full(input, (batch >> 2), X) * store(output, float, Init)
    Ensure exists (R : fp32), fp32_eq(R, rmax_values(Init, (batch@pre >> 2), X)) &&
           FloatArray::full(input@pre, (batch@pre >> 2), X) * store(output@pre, float, R) */'''


def lanes(var, lst):
    return 'UIntArray::full(%s.s, 8, %s)' % (var, lst)


COMMON = '''batch@pre %% 4 == 0 && input == input@pre + ((batch@pre - batch) >> 2) * sizeof(float) && output == output@pre &&
        no_nan(Init) && no_nan_list(X, (batch@pre >> 2)) && Zlength(X) == (batch@pre >> 2) &&
        FloatArray::full(input@pre, (batch@pre >> 2), X) * store(output@pre, float, Init) *
        %s * %s * %s * %s'''


def inv1():
    li = ' && '.join('lane_inv8(bits32(Init), bitsl(X), ((batch@pre - batch) >> 2), 32, %d, V%d)' % (8 * c, c) for c in range(4))
    return '''/*@ Inv exists V0 V1 V2 V3,
        0 <= batch && batch <= batch@pre && (batch@pre - batch) %% 128 == 0 &&
        %s &&
        ''' % li + COMMON % tuple(lanes('vmax%d' % c, 'V%d' % c) for c in range(4)) + ' */'


def inv2():
    return '''/*@ Inv exists V0 V1 V2 V3,
        0 <= batch && batch <= batch@pre && (batch@pre - batch) %% 32 == 0 &&
        lane_inv8(bits32(Init), bitsl(X), ((batch@pre - batch) >> 2), 8, 0, V0) &&
        ''' % () + COMMON % tuple(lanes('vmax%d' % c, 'V%d' % c) for c in range(4)) + ' */'


def once(text, pat, repl, flags=0):
    n = len(re.findall(pat, text, flags))
    if n != 1:
        sys.exit('gen_unit_x86: anchor %r matched %d times (expected 1)' % (pat, n))
    return re.sub(pat, lambda m: repl(m), text, flags=flags)


FN_HEAD = r'^(?:static inline )?(?:void|float)\s+%s\('


def function_span(t, name):
    m = re.search(FN_HEAD % re.escape(name), t, re.M)
    if not m:
        sys.exit('gen_unit_x86: function %s not found' % name)
    nxt = re.search(r'^(?:static |void |typedef |struct )', t[m.end():], re.M)
    end = m.end() + nxt.start() if nxt else len(t)
    return m.start(), end


def annotate_function(t, name, fn):
    a, b = function_span(t, name)
    return t[:a] + fn(t[a:b]) + t[b:]


def where(seg, call, clause):
    return once(seg, r'(\n\s*' + re.escape(call) + r')(;)', lambda m: m.group(1) + ' /*@ where ' + clause + ' */' + m.group(2))


def contract(seg, c):
    m = re.search(r'\)(\s*\{)', seg)
    return seg[:m.start() + 1] + '\n' + c + seg[m.start() + 1:]


def generate(norm, pkg, out, only=None):
    os.makedirs(out, exist_ok=True)
    for f in ('frontend.h', 'decls.h', 'Model.v'):
        open(os.path.join(out, f), 'w').write(open(os.path.join(pkg, 'contracts/x86', f)).read())
    t = open(norm).read()
    t = re.sub(r'^\s*//.*\n', '', t, flags=re.M)
    t = '#include "frontend.h"\n' + t
    t = once(t, r'(void qcp_assert\(int condition\))(;)', lambda m: m.group(1) + '\n' + QCP_ASSERT + m.group(2))
    t = once(t, r'(typedef __m256 xnn_simd_f32_t;)', lambda m: '#include "decls.h"\n' + m.group(1))
    for name, c in WRAPPERS.items():
        def f(seg, c=c, name=name):
            seg = contract(seg, c)
            if name == 'xnn_loadu_f32':
                seg = where(seg, 'qcpo__mm256_loadu_ps(qcp_r, ptr)', 'base=base,n=n,idx=idx,L=L')
            return seg
        t = annotate_function(t, name, f)

    def tail(seg):
        seg = contract(seg, TAIL_CONTRACT)
        seg = once(seg, r'(\n)([ \t]*for \(; num_elements != 0)', lambda m: m.group(1) + '  ' + TAIL_INV + '\n' + m.group(2))
        return seg
    t = annotate_function(t, 'load_tail_reduce_minmax_f32', tail)

    def kernel(seg):
        seg = once(seg, r'(params\))(\s*\{)', lambda m: m.group(1) + '\n' + KERNEL_CONTRACT + m.group(2))
        loops = list(re.finditer(r'(\n)([ \t]*for \(; batch >=)', seg))
        assert len(loops) == 2
        seg = seg[:loops[1].start()] + '\n  ' + inv2() + seg[loops[1].start():]
        seg = seg[:loops[0].start()] + '\n  ' + inv1() + seg[loops[0].start():]
        for k in range(4):
            seg = where(seg, 'xnn_loadu_f32(&vt%d, input + %d)' % (k, 8 * k),
                        'base=input@pre,n=(batch@pre >> 2),idx=((batch@pre - batch) >> 2) + %d,L=X' % (8 * k))
        seg = where(seg, 'xnn_loadu_f32(&vt, input)', 'base=input@pre,n=(batch@pre >> 2),idx=((batch@pre - batch) >> 2),L=X')
        seg = once(seg, r'(load_tail_reduce_minmax_f32\(\n\s*&output\[0\], &vmax0,\n\s*input, batch >> 2\n\s*\))(;)',
                   lambda m: m.group(1) + ' /*@ where base=input@pre,n=(batch@pre >> 2),idx=((batch@pre - batch) >> 2),L=X */' + m.group(2))
        return seg
    t = annotate_function(t, KERNEL, kernel)
    if only:
        for name in ('xnn_max_f32', 'xnn_reduce_max_f32', 'xnn_loadu_f32', 'xnn_set1_f32', 'load_tail_reduce_minmax_f32', KERNEL):
            if name not in only:
                a, b = function_span(t, name)
                t = t[:a] + t[b:]
    open(os.path.join(out, 'kernel.c'), 'w').write(t)


def c_tokens(text):
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
    text = re.sub(r'//.*', ' ', text)
    text = re.sub(r'^\s*#include.*$', ' ', text, flags=re.M)
    return re.findall(r'[A-Za-z_]\w*|\d+\.?\d*[fFuUlL]*|\S', text)


def token_check(norm, unit):
    return c_tokens(open(norm).read()) == c_tokens(open(unit).read())


if __name__ == '__main__':
    args = sys.argv[1:]
    only = None
    if '--only' in args:
        i = args.index('--only')
        only = args[i + 1].split(',')
        del args[i:i + 2]
    generate(args[0], args[1], args[2], only)
    if only is None:
        ok = token_check(args[0], os.path.join(args[2], 'kernel.c'))
        print('token check', 'OK' if ok else 'FAILED')
        sys.exit(0 if ok else 1)
