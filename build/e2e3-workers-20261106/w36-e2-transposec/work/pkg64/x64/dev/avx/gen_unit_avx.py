#!/usr/bin/env python3
"""Annotate the lowered x64 AVX 4x4 source (only comments are added) and assemble the QCP unit.
usage: gen_unit_avx.py <out.c>
input : x64/dev/avx/avx_pre.c (rule tool on the original source + shim preprocessing, see x64/mk_avx_pre.py).
The Int64Array view of `_mm256_loadu_si256` comes from the library (flag VEKTO_X86_LOADU_SI256_I64, intrinsics v1.7.3)."""
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = Path(os.environ.get('XT_LIB', '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.2'))
PROV = False   # the provisional contract is gone: library v1.7.3 provides the Int64 view
out = Path(sys.argv[1])

src_file = HERE / 'avx_pre.c'
if not src_file.exists():
    src_file = HERE / 'lowered/unit-avx.normalized.c'   # the approved flow: tool --preprocessed on the shim-preprocessed unit
full = src_file.read_text()
pre = full[:full.index('inline static size_t min')]
body = full[full.index('inline static size_t min'):]
kstart = body.index('void xnn_x64_transposec_ukernel__4x4_reuse_multi_avx(')
helpers, kernel = body[:kstart], body[kstart:]


def ul(x):
    return 'unsigned_last_nbits(%s, 64)' % x


NIN = 'xt_nin_rows(BH, IS, 8 * BW)'
NOUT = 'xt_nout(8, BW, BH, OS)'
W64 = '18446744073709551615'
FP = ('1 <= BW && 1 <= BH && xt_strideok(8, BW, BH, OS) == 1 && xt_strideok(8, BH, BW, IS) == 1 && 0 <= IS && IS <= %s && 0 <= OS && OS <= %s && '
      '0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s && Zlength(IN) == %s && Zlength(OLD) == %s && xt_bytes(IN) == 1'
      % (W64, W64, NIN, W64, NIN, NOUT, W64, NIN, NOUT))
FRAME = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_height == BH && tile_height == 4 && tile_width == 4 && tile_hbytes == 32 && tile_wbytes == 32 && '
         'input_reset == ' + ul('32 - xt_rd(BH, 4) * IS') + ' && output_reset == ' + ul('4 * OS - xt_rd(BH, 2) * 8'))
GP = ['0 <= g', '4 * g < BW', 'block_width == BW - 4 * g']
TAB = 'Int64Array::full(&mask_table, 7, xt_masktab)'
MK = 'x86_mm256_loadu_si256_i64(xt_masktab, rem ^ 3)'
VMASK = 'UIntArray::full(vmask.s, 8, ' + MK + ')'
REM = 'rem == xt_min(BW - 4 * g - 1, 3)'
RBND = 'rem <= 3 && 0 <= (size_t)&mask_table && 0 <= (rem ^ 3) && (rem ^ 3) <= 3 && (size_t)&mask_table + 55 <= %s' % W64
PI_ARR = 'UCharArray::full(PI, %s, IN)' % NIN


def heap(part):
    return PI_ARR + ' * UCharArray::full(PO, %s, %s)' % (NOUT, part)


def part(jm, ir):
    return 'xt_part(8, 4, IN, OLD, BW, BH, IS, OS, %s, %s)' % (jm, ir)


def optr(c, adv):
    return 'o%d == %s' % (c, ul('PO + 4 * g * OS + xt_al(%d, block_width, OS) + %s' % (c, adv)))


def optr_t(c, adv):
    return 'o%d == %s + %s' % (c, ul('PO + 4 * g * OS + xt_al(%d, block_width, OS)' % c), adv)


def cut(pure, seps, exs):
    return '/*@ Assert exists (g : Z)' + ''.join(' (%s : list Z)' % e for e in exs) + ', ' + ' && '.join(pure) + ' && ' + ' * '.join(seps) + ' */\n'


contract = ('\n/*@ With (IN : list Z) (OLD : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z)\n'
            '    Require input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH &&\n'
            '            1 <= BW && 1 <= BH && xt_strideok(8, BW, BH, OS) == 1 && xt_strideok(8, BH, BW, IS) == 1 &&\n'
            '            0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s &&\n'
            '            UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, OLD)\n'
            '    Ensure UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, xt_result(8, IN, OLD, BW, BH, IS, OS)) */\n'
            % (NIN, W64, NIN, NOUT, W64, NIN, NOUT, NIN, NOUT))
m = re.search(r'(void xnn_x64_transposec_ukernel__4x4_reuse_multi_avx\([^)]*\))\s*\{', kernel)
kernel = kernel[:m.end(1)] + contract + '{' + kernel[m.end():]


def sub1(old, new):
    global kernel
    assert kernel.count(old) == 1, old
    kernel = kernel.replace(old, new)


def outer_inv():
    ps = [FP, FRAME] + GP + ['i0 == ' + ul('PI + 32 * g'), 'o0 == ' + ul('PO + 4 * g * OS')]
    return 'exists g, ' + ' && '.join(ps) + ' && ' + TAB + ' * ' + heap(part('4 * g', '0'))


def row_inv():
    ps = [FP, FRAME] + GP + ['0 <= bh', 'bh <= BH', '(BH - bh) % 4 == 0', REM, 'i0 == ' + ul('PI + 32 * g + (BH - bh) * IS')]
    ps += [optr(c, '8 * (BH - bh)') for c in range(4)]
    return 'exists g, ' + ' && '.join(ps) + ' && ' + TAB + ' * ' + VMASK + ' * ' + heap(part('4 * g', 'BH - bh'))


entry0 = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH && ' + FP + ' && ' + heap('OLD'))
sub1('  const int64_t mask_table[7] = {-1, -1, -1, -1, 0, 0, 0};\n  ((void) 0);\n  ((void) 0);\n',
     '  const int64_t mask_table[7] = {-1, -1, -1, -1, 0, 0, 0};\n  ((void) 0);\n  ((void) 0);\n  /*@ Assert ' + entry0 + ' && ' + TAB + ' */\n')
sub1('  while (1) {\n', '  /*@ Inv ' + outer_inv() + ' */\n  while (1) {\n')

# ---------------------------------------------------------------- after rem: pointers, rem, the mask-table facts
rem_pure = [FP, FRAME] + GP + ['i0 == ' + ul('PI + 32 * g'), 'o0 == ' + ul('PO + 4 * g * OS')] + [optr_t(c, '0') for c in (1, 2, 3)] + [REM]
sub1('    const size_t rem = min(block_width - 1, 3);\n',
     '    const size_t rem = min(block_width - 1, 3);\n    /*@ Assert exists (g : Z), ' + ' && '.join(rem_pure + [RBND]) + ' && ' + TAB + ' * ' + heap(part('4 * g', '0')) + ' */\n')
sub1('    qcpo__mm256_loadu_si256(&vmask, (const __m256i*) ((uintptr_t) &mask_table[rem ^ 3]));\n',
     '    qcpo__mm256_loadu_si256(&vmask, (const __m256i*) ((uintptr_t) &mask_table[rem ^ 3])) /*@ where b = &mask_table, i = (rem ^ 3), n = 7, T = xt_masktab */;\n'
     '    /*@ Assert exists (g : Z), ' + ' && '.join(rem_pure) + ' && ' + TAB + ' * ' + VMASK + ' * ' + heap(part('4 * g', '0')) + ' */\n')
sub1('    for (; bh >= 4; bh -= 4) {\n', '    /*@ Inv ' + row_inv() + ' */\n    for (; bh >= 4; bh -= 4) {\n')

# where-clauses of the maskloads
kernel = re.sub(r'(qcpo__mm256_maskload_pd\(&v2_\d, (i\d), &vmask\));',
                lambda mm: mm.group(1) + ' /*@ where b = PI, n = %s, T = IN, i = ((size_t)%s - PI), M = %s */;' % (NIN, mm.group(2), MK), kernel)


# ---------------------------------------------------------------- the register file
def L(k, off):
    return 'x86_mm256_maskload_pd_b(%s, IN, %s)' % (MK, off)


def loop_off(k):
    return '(32 * g + (BH - bh) * IS + %d * IS)' % k


def net_loop(c):
    return 'xt_net(%s, %s, %s, %s, %d)' % (L(0, loop_off(0)), L(1, loop_off(1)), L(2, loop_off(2)), L(3, loop_off(3)), c)


JL = ['A%d' % k for k in range(4)] + ['B%d' % k for k in range(4)] + ['H1', 'H2']


def regs_loop():
    r = ['UIntArray::full(v2_%d.s, 8, A%d)' % (k, k) for k in range(4)]
    r += ['UIntArray::full(v1_%d.s, 8, B%d)' % (k, k) for k in range(4)]
    r += ['UIntArray::full(qcpv_h1.s, 4, H1)', 'UIntArray::full(qcpv_h2.s, 4, H2)']
    r += ['UIntArray::full(v0_%d.s, 8, %s)' % (c, net_loop(c)) for c in range(4)]
    return r


def loop_pure(done):
    ps = [FP, FRAME] + GP + ['4 <= bh', 'bh <= BH', '(BH - bh) % 4 == 0', REM, 'i0 == ' + ul('PI + 32 * g + (BH - bh) * IS + 4 * IS')]
    ps += [optr(c, '8 * (BH - bh)' + (' + 32' if (3 - c) < done else '')) for c in range(4)]
    return ps


def loop_cuts(text):
    res = []
    cur = part('4 * g', 'BH - bh')
    done = 0
    for line in text.splitlines(keepends=True):
        m = re.fullmatch(r'      qcpo__mm256_storeu_pd\(o(\d), &v0_(\d)\);\n', line)
        if m:
            c = int(m.group(1))
            assert c == int(m.group(2)) == 3 - done
            I = '(4 * g * OS + xt_al(%d, block_width, OS) + 8 * (BH - bh))' % c
            pure = loop_pure(done) + ['o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 32 <= %s' % (I, NOUT)]
            seps = [PI_ARR, TAB, VMASK] + regs_loop() + ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, 32)' % c,
                                                         'UCharArray::full(PO + %s + 32, %s - %s - 32, sublist(%s + 32, %s, %s))' % (I, NOUT, I, I, NOUT, cur)]
            res.append(cut(pure, seps, JL))
            res.append(line)
            cur = 'xt_put(%s, %s, x86_store_bytes_u(%s, 32))' % (cur, I, net_loop(c))
            continue
        res.append(line)
        if re.fullmatch(r'      o(\d) = \(double\*\) \(\(uintptr_t\) o\d \+ tile_hbytes\);\n', line):
            done += 1
            seps = [PI_ARR, TAB, VMASK] + regs_loop() + ['UCharArray::full(PO, %s, %s)' % (NOUT, cur)]
            res.append(cut(loop_pure(done), seps, JL))
    return ''.join(res)


a = kernel.index('    for (; bh >= 4; bh -= 4) {\n')
b = kernel.index('    if (bh != 0) {\n')
kernel = kernel[:a] + loop_cuts(kernel[a:b]) + kernel[b:]

# ---------------------------------------------------------------- the tail (0 < bh < 4)
TBASE = [FP, FRAME] + GP + ['0 < bh', 'bh < 4', 'bh <= BH', '(BH - bh) % 4 == 0', REM, 'i0 == ' + ul('PI + 32 * g + (BH - bh) * IS')]
BASE = '(32 * g + (BH - bh) * IS)'


def toff(r):
    return BASE if r == 0 else '(32 * g + (BH - bh) * IS + xt_min(%d, bh - 1) * IS)' % r


def net_tail(c):
    return 'xt_net(%s, %s, %s, U, %d)' % (L(0, toff(0)), L(1, toff(1)), L(2, toff(2)), c)


def iptr(r):
    return 'i%d == %s' % (r, ul('PI + 32 * g + (BH - bh) * IS + xt_min(%d, bh - 1) * IS' % r))


def tail_regs(lob):
    r = ['UIntArray::full(v2_%d.s, 8, A%d)' % (k, k) for k in range(3)] + ['UIntArray::full(v2_3.s, 8, U)']
    r += ['UIntArray::full(v1_%d.s, 8, B%d)' % (k, k) for k in range(4)]
    r += ['UIntArray::full(qcpv_h3.s, 4, H3)', 'UIntArray::full(qcpv_h4.s, 4, H4)']
    r += ['UIntArray::full(v0_%d.s, 8, %s)' % (c, net_tail(c)) for c in range(4)]
    r += ['UIntArray::full(v0_%d_lo.s, 4, xt_lo(%s, %s))' % (c, net_tail(c), lob(c)) for c in range(4)]
    return r


JT = ['A0', 'A1', 'A2', 'U', 'B0', 'B1', 'B2', 'B3', 'H3', 'H4']
TU = ['Zlength(U) == 8']
TB = [PI_ARR, TAB, VMASK]
TPURE = TBASE + [iptr(1), iptr(2)] + TU


def tcut(pure, seps, ex=JT):
    return cut(pure, seps, ex)


# i1 / i2 selects: cuts after the ifs
old1 = '      if (!!(bh < 2)) {\n        i1 = i0;\n      }\n'
sub1(old1, old1 + cut(TBASE + [iptr(1)] + [optr(c, '8 * (BH - bh)') for c in range(4)], TB + ['UIntArray::full(v2_0.s, 8, %s)' % L(0, toff(0)), 'UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', 'BH - bh'))], []))
old2 = '      if (!!(bh <= 2)) {\n        i2 = i1;\n      }\n'
sub1(old2, old2 + cut(TBASE + [iptr(1), iptr(2)] + [optr(c, '8 * (BH - bh)') for c in range(4)], TB + ['UIntArray::full(v2_0.s, 8, %s)' % L(0, toff(0)), 'UIntArray::full(v2_1.s, 8, %s)' % L(1, toff(1)), 'UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', 'BH - bh'))], []))

# T0: before `if (bh & 2)`
def tail_pure(adv_expr_by_c):
    return TPURE + [optr_t(c, adv_expr_by_c(c)) for c in range(4)]


def pre_o(c):
    return 'o%d' % c


def tail_block(text, kind):
    """kind 2: the (bh & 2) block, kind 1: the (bh & 1) block"""
    res = []
    done = 0
    for line in text.splitlines(keepends=True):
        if kind == 2:
            m = re.fullmatch(r'        qcpo__mm_storeu_pd\(o(\d), &v0_(\d)_lo\);\n', line)
        else:
            m = re.fullmatch(r'        qcpo__mm_storel_pd\(o(\d), &v0_(\d)_lo\);\n', line)
        if m:
            c = int(m.group(1))
            assert c == int(m.group(2)) == 3 - done, (c, done)
            if kind == 2:
                cur = part('4 * g', 'BH - bh')
                base_ir = '(BH - bh)'
                for cc in range(3, c, -1):
                    Ic = '(4 * g * OS + xt_al(%d, block_width, OS) + 8 * %s)' % (cc, base_ir)
                    cur = 'xt_put(%s, %s, x86_store_bytes_u(xt_lo(%s, 0), 16))' % (cur, Ic, net_tail(cc))
                wid = 16
                lob = lambda cc: '1' if cc > c else '0'
                advf = lambda cc: '8 * (BH - bh)' + (' + 16' if cc > c else '')
                need = ['2 <= bh']
            else:
                cur = part('4 * g', '(BH - bh) + 2 * (bh / 2)')
                base_ir = '((BH - bh) + 2 * (bh / 2))'
                for cc in range(3, c, -1):
                    Ic = '(4 * g * OS + xt_al(%d, block_width, OS) + 8 * %s)' % (cc, base_ir)
                    cur = 'xt_put(%s, %s, x86_store_bytes_u(xt_lo(%s, bh / 2), 8))' % (cur, Ic, net_tail(cc))
                wid = 8
                lob = lambda cc: 'bh / 2'
                advf = lambda cc: '8 * (BH - bh) + 16 * (bh / 2)'
                need = ['bh % 2 == 1']
            I = '(4 * g * OS + xt_al(%d, block_width, OS) + 8 * %s)' % (c, base_ir)
            pure = tail_pure(advf) + need + ['o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + %d <= %s' % (I, wid, NOUT)]
            seps = TB + tail_regs(lob) + ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, %d)' % (c, wid),
                                          'UCharArray::full(PO + %s + %d, %s - %s - %d, sublist(%s + %d, %s, %s))' % (I, wid, NOUT, I, wid, I, wid, NOUT, cur)]
            res.append(tcut(pure, seps))
            res.append(line)
            cur2 = 'xt_put(%s, %s, x86_store_bytes_u(xt_lo(%s, %s), %d))' % (cur, I, net_tail(c), '0' if kind == 2 else 'bh / 2', wid)
            if kind == 1:
                done += 1
                lob2 = lambda cc: 'bh / 2'
                seps2 = TB + tail_regs(lob2) + ['UCharArray::full(PO, %s, %s)' % (NOUT, cur2)]
                res.append(tcut(tail_pure(lambda cc: '8 * (BH - bh) + 16 * (bh / 2)') + need, seps2))
            continue
        res.append(line)
        if kind == 2 and re.fullmatch(r'        o(\d) \+= 2;\n', line):
            done += 1
            c = int(re.fullmatch(r'        o(\d) \+= 2;\n', line).group(1))
            lob2 = lambda cc: '1' if cc >= c else '0'
            advf2 = lambda cc: '8 * (BH - bh)' + (' + 16' if cc >= c else '')
            cur = part('4 * g', 'BH - bh')
            for cc in range(3, c - 1, -1):
                Ic = '(4 * g * OS + xt_al(%d, block_width, OS) + 8 * (BH - bh))' % cc
                cur = 'xt_put(%s, %s, x86_store_bytes_u(xt_lo(%s, 0), 16))' % (cur, Ic, net_tail(cc))
            seps2 = TB + tail_regs(lob2) + ['UCharArray::full(PO, %s, %s)' % (NOUT, cur)]
            res.append(tcut(tail_pure(advf2) + ['2 <= bh'], seps2))
    return ''.join(res)


# T0 : after the four v0_c_lo casts
LO_ZERO = lambda c: '0'
T0 = tcut(tail_pure(lambda c: '8 * (BH - bh)'), TB + tail_regs(LO_ZERO) + ['UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', 'BH - bh'))])
i2 = kernel.index('      if (bh & 2) {\n')
i1 = kernel.index('      if (bh & 1) {\n')
iend = kernel.index('    i0 = (const double*) ((uintptr_t) i0 + input_reset);\n')
head = kernel[:i2]
s2 = tail_block(kernel[i2:i1], 2)
s1 = tail_block(kernel[i1:iend], 1)
assert s1.endswith('      }\n    }\n'), repr(s1[-60:])
LO_B = lambda c: 'bh / 2'
T1 = tcut(tail_pure(lambda c: '8 * (BH - bh) + 16 * (bh / 2)'), TB + tail_regs(LO_B) + ['UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', '(BH - bh) + 2 * (bh / 2)'))])
Mpure = [FP, FRAME] + GP + ['0 <= bh', 'bh < 4', 'bh <= BH', '(BH - bh) % 4 == 0', REM, 'i0 == ' + ul('PI + 32 * g + (BH - bh) * IS')]
Mpure += [optr_t(c, '8 * ((BH - bh) + 2 * (bh / 2))') for c in range(4)]
M = '/*@ Assert exists (g : Z), ' + ' && '.join(Mpure) + ' && ' + TAB + ' * ' + VMASK + ' * ' + heap(part('4 * g', 'BH')) + ' */\n'
kernel = head + T0 + s2 + T1 + s1 + M + kernel[iend:]

# ---------------------------------------------------------------- helpers with contracts, the unit
helpers_c = helpers
helpers_c = helpers_c.replace('inline static size_t min(size_t a, size_t b) {',
                              'inline static size_t min(size_t a, size_t b)\n/*@ Require emp\n    Ensure __return == xt_min(a@pre, b@pre) */\n{', 1)
helpers_c = helpers_c.replace('inline static size_t doz(size_t a, size_t b) {',
                              'inline static size_t doz(size_t a, size_t b)\n/*@ Require emp\n    Ensure __return == xt_doz(a@pre, b@pre) */\n{', 1)
helpers_c = helpers_c.replace('inline static size_t round_down_po2(size_t n, size_t q) {',
                              'inline static size_t round_down_po2(size_t n, size_t q)\n/*@ Require (q - 2) * (q - 4) == 0 && 2 <= q && q <= 4 && emp\n    Ensure __return == xt_rd(n@pre, q@pre) */\n{', 1)

lib_x86 = (LIB / 'x86/x86_contracts.h').read_text()
# DEVELOPMENT: replace the library declarations of qcpo__mm256_loadu_si256 (byte / int views) by the provisional Int64Array contract
if PROV:
    lib_x86, nrem = re.subn(r'(?:#if[^\n]*\n)?void qcpo__mm256_loadu_si256\(.*?\*/;\n(?:#endif\n)?', '', lib_x86, flags=re.S)
    assert nrem >= 3, nrem
else:
    prov_off = True
prov = '''
/*@ Import Coq Require Import XtLibG.XtAvxProv */
/*@ Extern Coq (x86_mm256_loadu_si256_i64 : list Z -> Z -> list Z)
               (Int64Array::full : Z -> Z -> list Z -> Assertion) */
void qcpo__mm256_loadu_si256(__m256i *qcp_r, const __m256i_u *a0)
/*@ With (b : Z) (i : Z) (n : Z) (T : list Z)
    Require a0 == pointer_offset(b, i, long long) && 0 <= i && i + 4 <= n && Int64Array::full(b, n, T) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure Int64Array::full(b, n, T) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_loadu_si256_i64(T, i)) */;
'''
shim = '\n#define VEKTO_X86_BYTES_UCHAR\n#define VEKTO_X86_LOADU_SI256_I64\n'
decls = r'''
/*@ Import Coq Require Import XtLib.XtBaseE */
/*@ Import Coq Require Import XtLib.XtDefs */
/*@ Import Coq Require Import XtLib.XtX86 */
/*@ Import Coq Require Import XtLibG.XtAvx */
/*@ Import Coq Require Import XtLibG.XtAvxProf */
/*@ Import Coq Require Import XtLibG.XtI64Mask */
/*@ Extern Coq (xt_nin_rows : Z -> Z -> Z -> Z)
               (xt_nout : Z -> Z -> Z -> Z -> Z)
               (xt_strideok : Z -> Z -> Z -> Z -> Z)
               (xt_bytes : list Z -> Z)
               (xt_doz : Z -> Z -> Z)
               (xt_rd : Z -> Z -> Z)
               (xt_al : Z -> Z -> Z -> Z)
               (xt_min : Z -> Z -> Z)
               (xt_net : list Z -> list Z -> list Z -> list Z -> Z -> list Z)
               (xt_lo : list Z -> Z -> list Z)
               (xt_masktab : list Z)
               (xt_put : list Z -> Z -> list Z -> list Z)
               (xt_part : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (Zlength : {A} -> list A -> Z) */
'''
# drop the typedefs of the preamble that the library already declares
pre2_lines = []
for ln in pre.splitlines(keepends=True):
    if ln.startswith('typedef') and ln.strip() in lib_x86:
        continue
    pre2_lines.append(ln)
pre2 = ''.join(pre2_lines)
unit = shim + lib_x86 + (prov if PROV else '') + decls + '/*@ include strategies "xt_x86.strategies" */\n' + pre2 + helpers_c + kernel
out.write_text(unit)
print('wrote', out, len(unit))
