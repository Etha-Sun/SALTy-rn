"""Deterministic generator of the annotated NEON kernel unit (frontend.h, decls.h, kernel.c) of an s8/u8 rmin/rmax/rminmax
package from the shared NEON contract library, impl/<t>-neon.h, the normalized (rule-tool) kernel and the bridge contract.

The text of every function comes from impl/<t>-neon.h or from the normalized kernel; this generator only inserts
/*@ ... */ comments (contracts, Inv, Assert, where).  Token identity (comments ignored) is asserted here and re-checked
by proof/check.py."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

LIB = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def read(p):
    with open(p) as f:
        return f.read()


def tokens(text):
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
    text = re.sub(r'//[^\n]*', ' ', text)
    return re.findall(r'[A-Za-z_]\w*|\d+|\S', text)


def extract_function(text, name):
    m = re.search(r'^[^\n]*\b' + name + r'\(', text, re.M)
    start = m.start()
    prev = text.rfind('\n', 0, start - 1) + 1
    if 'static XNN_INLINE' in text[prev:start] and 'static XNN_INLINE' not in text[start:m.end()]:
        start = prev
    brace = text.index('{', m.end())
    depth, i = 0, brace
    while True:
        if text[i] == '{':
            depth += 1
        elif text[i] == '}':
            depth -= 1
            if depth == 0:
                break
        i += 1
    return text[start:i + 1]


def insert_before_brace(fn_text, comment):
    i = fn_text.index('{')
    return fn_text[:i].rstrip() + '\n' + comment + '\n' + fn_text[i:]


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


class Chain:
    """One accumulator pair (op min or max) of a kernel: names used in contracts, invariants and hand proofs."""

    def __init__(self, k, op, second):
        self.op = op
        self.z = 'z' + op
        self.acc = 'v' + op
        self.loc = op + '0'
        self.lane_inv = 'lane_inv_' + op
        self.rv = 'r%s_values' % op
        self.init = ('Imax' if op == 'max' else 'Imin') if k.two else 'Init'
        self.V0, self.V1 = ('W0', 'W1') if (k.two and op == 'max') else ('V0', 'V1')
        self.xnn = 'xnn_%s_%s' % (op, k.t)
        self.red = 'xnn_reduce_%s_%s' % (op, k.t)
        self.cell = ('pointer_offset(output, sizeof(%s), %s)' % (k.ty['ST'], k.ty['ST']) if (k.two and op == 'max') else 'output')
        self.cell_pre = self.cell.replace('output', 'output@pre')
        self.ptr_idx = 1 if (k.two and op == 'max') else 0


def chains(k):
    return [Chain(k, op, k.two) for op in k.ops]


def vec(name, lst, ST, n=16):
    return ' * '.join('store(&(%s.s%d),%s,%s[%d])' % (name, i, ST, lst, i) for i in range(n))


def build_kernel_unit(k, lowered_text, header_text, bridge_c):
    t, ty = k.t, k.ty
    ST, ARR, CT, LO, HI = ty['ST'], ty['ARR'], ty['CT'], ty['LO'], ty['HI']
    LANE = 'lane8s' if t == 's8' else 'lane8u'
    LST = t + '_list'
    cs = chains(k)
    A16 = ['a%d' % i for i in range(16)]
    w16 = ' '.join('(%s:Z)' % a for a in A16)
    simd = 'xnn_simd_%s_t' % t

    # ---- header functions ----
    names = ['xnn_set1_' + t, 'xnn_loadu_' + t] + [c.xnn for c in cs] + [c.red for c in cs]
    H = {n: extract_function(header_text, n) for n in names}
    orig_h = dict(H)
    st16 = lambda base, f: ' * '.join('store(&(%s.s%d),%s,%s)' % (base, i, ST, f(i)) for i in range(16))
    H['xnn_set1_' + t] = insert_before_brace(H['xnn_set1_' + t], '/*@ Require %s <= v && v <= %s && emp\n    Ensure %s */' % (
        LO, HI, st16('__return', lambda i: 'v')))
    ld = 'xnn_loadu_' + t
    H[ld] = insert_before_brace(H[ld], '''/*@ With (base:Z) (count:Z) (idx:Z) (L:list Z)
    Require 0 <= idx && idx + 16 <= count && ptr == base + idx && %s::full(base, count, L)
    Ensure %s::full(base, count, L) * %s */''' % (ARR, ARR, st16('__return', lambda i: 'L[idx + %d]' % i)))
    H[ld] = replace_once(H[ld], 'return vld1q_%s(ptr);' % t, 'return vld1q_%s(ptr) /*@ where base=base,count=count,idx=idx,L=L */;' % t)
    for c in cs:
        n = c.xnn
        q = 'v%sq_%s' % (c.op, t)
        H[n] = insert_before_brace(H[n], '/*@ With ' + ' '.join('(%s:Z)' % x for x in A16 + ['b%d' % i for i in range(16)]) +
                                   '\n    Require ' + st16('a', lambda i: 'a%d' % i) + ' * ' + st16('b', lambda i: 'b%d' % i) +
                                   '\n    Ensure ' + st16('__return', lambda i: '%s(a%d, b%d)' % (c.z, i, i)) + ' */')
        H[n] = replace_once(H[n], 'return %s(a, b);' % q, 'return %s(a, b) /*@ where a=&a,b=&b */;' % q)
        z = c.z
        tree = ('zOP(zOP(zOP(zOP(a0, a1), zOP(a2, a3)), zOP(zOP(a4, a5), zOP(a6, a7))), '
                'zOP(zOP(zOP(a8, a9), zOP(a10, a11)), zOP(zOP(a12, a13), zOP(a14, a15))))').replace('zOP', z)
        H[c.red] = insert_before_brace(H[c.red], '/*@ With ' + w16 + '\n    Require ' +
                                       ' && '.join('%s <= a%d && a%d <= %s' % (LO, i, i, HI) for i in range(16)) + ' && ' +
                                       st16('a', lambda i: 'a%d' % i) + '\n    Ensure __return == ' + tree + ' */')

    # ---- kernel ----
    kernel = extract_function(lowered_text, k.neon_fn)
    orig_kernel = kernel
    m = re.search(r'void ' + k.neon_fn + r'\([^)]*\)\s*(/\*@.*?\*/)\s*;', bridge_c, re.S)
    assert m, 'neon contract not found in bridge.c'
    kernel = insert_before_brace(kernel, m.group(1))

    two = k.two
    if two:
        rngs = ' && '.join('%s <= %s && %s <= %s' % (LO, c.init, c.init, HI) for c in cs)
    else:
        rngs = '%s <= Init && Init <= %s' % (LO, HI)
    PURE = ('0 < batch@pre && batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && ' + rngs +
            ' && %s(A, batch@pre) && output == output@pre && params == params@pre && '
            '0 <= batch && batch <= batch@pre && input == input@pre + (batch@pre - batch)') % LST
    EX = 'exists ' + ' '.join('(%s:list Z)' % v for c in cs for v in (c.V0, c.V1)) + ', '
    SPAT = '%s::full(input@pre, batch@pre, A) * ' % ARR + ' * '.join('store(%s, %s, %s)' % (c.cell, ST, c.init) for c in cs)

    def vecs():
        return ' * '.join(vec(c.acc + str(j), v, ST) for c in cs for j, v in enumerate((c.V0, c.V1)))

    def inv(*parts):
        return '  /*@ Inv Assert ' + ' &&\n      '.join(parts[:-1]) + ' &&\n      ' + parts[-1] + ' */\n'

    li1 = ' && '.join('%s(%s, A, batch@pre - batch, 32, %d, %s)' % (c.lane_inv, c.init, off, v)
                      for c in cs for off, v in ((0, c.V0), (16, c.V1)))
    li2 = ' && '.join('%s(%s, A, batch@pre - batch, 16, 0, %s)' % (c.lane_inv, c.init, c.V0) for c in cs)
    INV1 = inv(EX + PURE, li1, SPAT + ' * ' + vecs())
    INV2 = inv(EX + PURE, li2, SPAT + ' * ' + vecs())
    FACT = ' && '.join('%s == %s(%s, batch@pre - batch, A) && %s <= %s && %s <= %s' % (
        c.loc, c.rv, c.init, LO, c.loc, c.loc, HI) for c in cs)
    INV3 = inv(EX + PURE, 'batch < batch@pre && ' + FACT, SPAT + ' * ' + vecs())

    kernel = replace_once(kernel, '  for (; batch >= 32 * sizeof(%s); batch -= 32 * sizeof(%s)) {' % (CT, CT),
                          INV1 + '  for (; batch >= 32 * sizeof(%s); batch -= 32 * sizeof(%s)) {' % (CT, CT))
    kernel = replace_once(kernel, '  for (; batch >= xnn_simd_bytes_%s; batch -= xnn_simd_bytes_%s) {' % (t, t),
                          INV2 + '  for (; batch >= xnn_simd_bytes_%s; batch -= xnn_simd_bytes_%s) {' % (t, t))
    kernel = replace_once(kernel, '    } while (batch != 0);', '    } ' + INV3.lstrip().rstrip('\n') + '\n    while (batch != 0);')

    initr = ' && '.join('%s <= %s && %s <= %s' % (LO, c.init, c.init, HI) for c in cs)
    kernel = replace_once(kernel, '  assert(batch %% sizeof(%s) == 0);' % CT,
                          '  /*@ Assert 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&\n'
                          '      batch == batch@pre && input == input@pre && output == output@pre && params == params@pre &&\n'
                          '      ' + initr + ' && ' + LST + '(A, batch) && batch % sizeof(' + ST + ') == 0 &&\n'
                          '      ' + ARR + '::full(input, batch, A) * ' + ' * '.join('store(%s, %s, %s)' % (c.cell, ST, c.init) for c in cs) + ' */\n'
                          '  assert(batch % sizeof(' + CT + ') == 0);')
    cells = ' * '.join('store(pointer_offset(output, %d, %s), %s, %s)' % (c.ptr_idx, ST, ST, c.init) for c in cs)
    kernel = replace_once(kernel, '  assert(xnn_simd_size_%s == 16);' % t,
                          '  assert(xnn_simd_size_%s == 16);\n' % t +
                          '  /*@ Assert 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&\n'
                          '      batch == batch@pre && input == input@pre && output == output@pre && params == params@pre &&\n'
                          '      ' + initr + ' && ' + LST + '(A, batch) &&\n'
                          '      ' + ARR + '::full(input, batch, A) * ' + cells + ' */')

    def where(idx):
        return '/*@ where base=input@pre,count=batch@pre,idx=%s,L=A */' % idx

    ld = 'xnn_loadu_' + t
    if two:
        kernel = replace_once(kernel, '%s(input + 0 * xnn_simd_size_%s);' % (ld, t), '%s(input + 0 * xnn_simd_size_%s) %s;' % (ld, t, where('input-input@pre+0*16')))
        kernel = replace_once(kernel, '%s(input + 1 * xnn_simd_size_%s);' % (ld, t), '%s(input + 1 * xnn_simd_size_%s) %s;' % (ld, t, where('input-input@pre+1*16')))
    else:
        kernel = replace_once(kernel, '%s(input + 0 * xnn_simd_size_%s);' % (ld, t), '%s(input + 0 * xnn_simd_size_%s) %s;' % (ld, t, where('input-input@pre+0*16')))
        kernel = replace_once(kernel, '%s(input + 1 * xnn_simd_size_%s);' % (ld, t), '%s(input + 1 * xnn_simd_size_%s) %s;' % (ld, t, where('input-input@pre+1*16')))
    kernel = replace_once(kernel, '%s(input);' % ld, '%s(input) %s;' % (ld, where('input-input@pre')))
    for c in cs:
        a, x = c.acc, c.xnn
        for call, bind in [('%s(%s0, vt0);' % (x, a), 'a=&%s0,b=&vt0' % a), ('%s(%s1, vt1);' % (x, a), 'a=&%s1,b=&vt1' % a),
                           ('%s(%s0, %s1);' % (x, a, a), 'a=&%s0,b=&%s1' % (a, a)), ('%s(%s0, vt);' % (x, a), 'a=&%s0,b=&vt' % a),
                           ('%s(%s0);' % (c.red, a), 'a=&%s0' % a)]:
            kernel = replace_once(kernel, call, call[:-1] + ' /*@ where ' + bind + ' */;')

    def state(extra):
        return EX + PURE + ' &&\n      ' + extra + ' &&\n      ' + SPAT + ' * ' + vecs()

    last = cs[-1]
    stmt = '%s %s = %s(%s0) /*@ where a=&%s0 */;' % (CT, last.loc, last.red, last.acc, last.acc)
    kernel = replace_once(kernel, stmt, stmt + '\n  /*@ Assert ' + state(FACT) + ' */')
    RD = 'const %s vt = *input;' % CT
    cell_pts = ' * '.join('store(%s, %s, %s)' % (c.cell, ST, c.init) for c in cs)
    kernel = replace_once(kernel, RD,
                          '/*@ Assert ' + EX + PURE + ' &&\n      batch != 0 && ' + FACT + ' &&\n      ' +
                          '%s::missing_i(input@pre, batch@pre - batch, 0, batch@pre, A) * ' % ARR +
                          'store(input, %s, A[batch@pre - batch]) * ' % ST + cell_pts + ' * ' + vecs() + ' */\n      ' + RD)

    DEFS = ['typedef %s %s;' % (('int8x16_t' if t == 's8' else 'uint8x16_t'), simd), '#define xnn_simd_size_%s 16' % t,
            '#define xnn_simd_bytes_%s (xnn_simd_size_%s * sizeof(%s))' % (t, t, CT)]
    for d in DEFS:
        assert d in header_text.splitlines(), d
    assert tokens(kernel) == tokens(orig_kernel)
    for n in H:
        assert tokens(H[n]) == tokens(orig_h[n]), n

    unit = '\n'.join(DEFS) + '\n\n'
    for n in names:
        unit += H[n] + '\n\n'
    unit += kernel + '\n'
    return unit


def generate(k, out, pkg, lowered=None, impl_root=None):
    os.makedirs(out, exist_ok=True)
    pre = '#define VEK_U8\n' if k.ty['U'] else ''
    with open(os.path.join(out, 'frontend.h'), 'w') as f:
        f.write(pre + read(os.path.join(LIB, 'contracts/neon/frontend.h')))
    with open(os.path.join(out, 'decls.h'), 'w') as f:
        f.write(read(os.path.join(LIB, 'contracts/neon/decls.h')))
    lowered = lowered or os.path.join(pkg, 'proof/lowered/neon', '%s-neon-u32-acc2.normalized.c' % k.key)
    unit = build_kernel_unit(k, read(lowered), read(os.path.join(impl_root or pkg, k.neon_hdr)), read(os.path.join(pkg, 'proof/bridge/bridge.c')))
    with open(os.path.join(out, 'kernel.c'), 'w') as f:
        f.write('#include "frontend.h"\n#include "decls.h"\n\n' + unit)
