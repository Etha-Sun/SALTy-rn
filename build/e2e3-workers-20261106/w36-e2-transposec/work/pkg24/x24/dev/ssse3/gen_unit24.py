#!/usr/bin/env python3
"""Annotate the lowered x24 SSSE3 4x4 source (only comments are added, plus the qcp_assume_aligned calls [VEKTO-M-local-aligned], one per record of the
alignments side file written by the rule tool, R64b) and assemble the QCP unit.
usage: gen_unit24.py <out.c>
input : lowered/unit-ssse3.normalized.c (gcc -E shim preprocessing + repository rule tool --preprocessed, flow A, real XNN_ALIGN shim x24/shim, --local-aligned-sidefile); lowered/unit-ssse3.alignments.json."""
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = Path(os.environ.get('XT_LIB', '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.3'))
out = Path(sys.argv[1])

full = (HERE / 'lowered/unit-ssse3.normalized.c').read_text()
pre = full[:full.index('inline static size_t doz')]
body = full[full.index('inline static size_t doz'):]
kstart = body.index('void xnn_x24_transposec_ukernel__4x4_ssse3(')
helpers, kernel = body[:kstart], body[kstart:]


def ul(x):
    return 'unsigned_last_nbits(%s, 64)' % x


NIN = 'xt_nin_rows(BH, IS, xt_last24(BW))'
NOUT = 'xt_nout(3, BW, BH, OS)'
W64 = '18446744073709551615'
FP = ('1 <= BW && 1 <= BH && xt_strideok_all(3, BW, BH, OS) == 1 && xt_strideok_all(3, BH, BW, IS) == 1 && 0 <= IS && IS <= %s && 0 <= OS && OS <= %s && '
      '0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s && Zlength(IN) == %s && Zlength(OLD) == %s && xt_bytes(IN) == 1'
      % (W64, W64, NIN, W64, NIN, NOUT, W64, NIN, NOUT))
FRAME = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_height == BH && tile_height == 4 && tile_width == 4 && tile_wbytes == 12 && '
         'tile_stride == ' + ul('4 * IS') + ' && input_reset == ' + ul('12 - xt_rd(BH, 4) * IS') + ' && output_reset == ' + ul('4 * OS - BH * 3'))
GP = ['0 <= g', '4 * g < BW', 'block_width == BW - 4 * g']
PI_ARR = 'UCharArray::full(PI, %s, IN)' % NIN
POSARR = ['UCharArray::full(pos%d, 16, xt_pos%d)' % (k, k) for k in range(6)]
VPERM = ['UIntArray::full(vperm%d.s, 4, x86_mm_loadu_si128_b(xt_pos%d, 0))' % (k, k) for k in range(6)]
ALIGNED = ' && '.join('pos%d %% 16 == 0' % k for k in range(6))
FP = FP + ' && ' + ALIGNED


def heap(part):
    return PI_ARR + ' * UCharArray::full(PO, %s, %s)' % (NOUT, part)


def part(jm, ir):
    return 'xt_part(3, 4, IN, OLD, BW, BH, IS, OS, %s, %s)' % (jm, ir)


def optr(c, adv):
    """o_c = (the wrapped address of column slot c) + adv  (pointer arithmetic `o += k` does not wrap)"""
    return 'o%d == %s + %s' % (c, ul('PO + 4 * g * OS + xt_al(%d, block_width, OS)' % c), adv)


def iptr_loop(r, rows):
    return 'i%d == %s' % (r, ul('PI + 12 * g + (%s) * IS + %d * IS' % (rows, r)))


CURG = ['G3']


def G(s, n):
    return re.sub(r'\bg\b', n, s)


def cut(pure, seps, exs):
    return G('/*@ Assert exists (g : Z)' + ''.join(' (%s : list Z)' % e for e in exs) + ', ' + ' && '.join(pure) + ' && ' + ' * '.join(seps) + ' */\n', CURG[0])


contract = ('\n/*@ With (IN : list Z) (OLD : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z)\n'
            '    Require input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH &&\n'
            '            1 <= BW && 1 <= BH && xt_strideok_all(3, BW, BH, OS) == 1 && xt_strideok_all(3, BH, BW, IS) == 1 &&\n'
            '            0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s &&\n'
            '            UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, OLD)\n'
            '    Ensure UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, xt_result(3, IN, OLD, BW, BH, IS, OS)) */\n'
            % (NIN, W64, NIN, NOUT, W64, NIN, NOUT, NIN, NOUT))
m = re.search(r'(void xnn_x24_transposec_ukernel__4x4_ssse3\([^)]*\))\s*\{', kernel)
kernel = kernel[:m.end(1)] + contract + '{' + kernel[m.end():]


def sub1(old, new):
    global kernel
    assert kernel.count(old) == 1, old
    kernel = kernel.replace(old, new)


# ---------------------------------------------------------------- [VEKTO-M-local-aligned]: one qcp_assume_aligned per record of the rule tool's alignments side file (R64b)
import json
recs = json.loads((HERE / 'lowered/unit-ssse3.alignments.json').read_text())['alignments']
assert len(recs) == 6 and [r['variable'] for r in recs] == ['pos%d' % k for k in range(6)], recs
for r in recs:
    assert r['function'] == 'xnn_x24_transposec_ukernel__4x4_ssse3' and r['alignment'] == 16 and r['type'] == 'const uint8_t[16]', r
    decl = re.search(r'  (?:/\* R64: [^*]*\*/ )?const uint8_t %s\[16\] = \{[^}]*\};\n' % r['variable'], kernel).group(0)
    sub1(decl, decl + '  qcp_assume_aligned(&%s[0], %d);\n' % (r['variable'], r['alignment']))

entry0 = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH && ' + FP + ' && '
          + heap('OLD') + ' * ' + ' * '.join(POSARR))
sub1('  ((void) 0);\n  ((void) 0);\n  ((void) 0);\n  ((void) 0);\n  const size_t tile_height = 4;',
     '  /*@ Assert ' + entry0 + ' */\n  ((void) 0);\n  ((void) 0);\n  ((void) 0);\n  ((void) 0);\n  const size_t tile_height = 4;')
for k in range(6):
    sub1('  qcpo__mm_load_si128(&vperm%d, (const __m128i*) pos%d);\n' % (k, k),
         '  qcpo__mm_load_si128(&vperm%d, (const __m128i*) pos%d) /*@ where b = pos%d, i = 0, n = 16, T = xt_pos%d */;\n' % (k, k, k, k))


def outer_inv():
    ps = [FP, FRAME] + GP + ['i%d == %s' % (r, ul('PI + 12 * g + %d * IS' % r)) for r in range(4)] + ['o%d == %s' % (c, ul('PO + (4 * g + %d) * OS' % c)) for c in range(4)]
    return 'exists g, ' + ' && '.join(ps) + ' && ' + heap(part('4 * g', '0')) + ' * ' + ' * '.join(POSARR + VPERM)


def row_inv():
    ps = [FP, FRAME] + GP + ['0 <= bh', 'bh <= BH', '(BH - bh) % 4 == 0'] + [iptr_loop(r, 'BH - bh') for r in range(4)]
    ps += [optr(c, '3 * (BH - bh)') for c in range(4)]
    return 'exists g, ' + ' && '.join(ps) + ' && ' + heap(part('4 * g', 'BH - bh')) + ' * ' + ' * '.join(POSARR + VPERM)


sub1('  while (1) {\n', '  /*@ Inv ' + G(outer_inv(), 'G0') + ' */\n  while (1) {\n')
sub1('    size_t bh = block_height;\n    for (; bh >= 4; bh -= 4) {',
     '    size_t bh = block_height;\n    /*@ Inv ' + G(row_inv(), 'G2') + ' */\n    for (; bh >= 4; bh -= 4) {')
kernel = re.sub(r'(qcpo__mm_loadu_si128\(&\w+, \(const __m128i\*\) (\w+)\));',
                lambda mm: mm.group(1) + ' /*@ where b = PI, n = %s, T = IN, i = ((size_t)%s - PI) */;' % (NIN, mm.group(2)), kernel)


# ---------------------------------------------------------------- the alias selects (cuts after each)
def alias_cut(k):
    """after the select of o_k (k = 1..3)"""
    ps = [FP, FRAME] + GP + ['i%d == %s' % (r, ul('PI + 12 * g + %d * IS' % r)) for r in range(4)] + [optr(0, '0')]
    ps += [optr(c, '0') if c <= k else 'o%d == %s' % (c, ul('PO + (4 * g + %d) * OS' % c)) for c in range(1, 4)]
    return G('/*@ Assert exists (g : Z), ' + ' && '.join(ps) + ' && ' + heap(part('4 * g', '0')) + ' * ' + ' * '.join(POSARR + VPERM) + ' */\n', 'G1')


for k, cond in zip(range(1, 4), ['block_width < 2', 'block_width <= 2', 'block_width < 4']):
    old = '    if (!!(%s)) {\n      o%d = o0;\n    }\n' % (cond, k)
    sub1(old, old + alias_cut(k))

# ---------------------------------------------------------------- the register file inside the row body
BASEP = POSARR + VPERM


def reg(name, val):
    return 'UIntArray::full(%s.s, 4, %s)' % (name, val)


def loop_pure(extra_o, done_ptr):
    """the loop body after the network (i advanced); extra_o(c) = additional offset of o_c"""
    ps = [FP, FRAME] + GP + ['4 <= bh', 'bh <= BH', '(BH - bh) % 4 == 0'] + [iptr_loop(r, 'BH - bh + 4') for r in range(4)]
    ps += [optr(c, '3 * (BH - bh)' + extra_o(c)) for c in range(4)]
    return ps


# junk registers of the loop body (declaration order): v0..v3, v1_0..v1_3, v3_0..v3_2, qcpv_h1, qcpv_h2, qcpv_h3, qcpv_h4
JL = (['A%d' % r for r in range(4)] + ['B%d' % r for r in range(4)] + ['C%d' % r for r in range(3)] + ['H%d' % r for r in range(1, 5)])


def loop_junk():
    r = [reg('v%d' % k, 'A%d' % k) for k in range(4)] + [reg('v1_%d' % k, 'B%d' % k) for k in range(4)] + [reg('v3_%d' % k, 'C%d' % k) for k in range(3)]
    r += [reg('qcpv_h%d' % k, 'H%d' % k) for k in range(1, 5)]
    return r


def loop_pointer_extra(c, bumped8, bumped4):
    return (' + 8' if c in bumped8 else '') + (' + 4' if c in bumped4 else '')


def loop_cuts(text):
    """cuts of the 4-row loop body: before each of the eight stores and after the last bump of the strip"""
    res = []
    cur = part('4 * g', 'BH - bh')
    phase = 1                  # 1: storel (8 bytes), 2: u32 stores
    done = 0                   # stores finished in the phase
    ndup = 0
    for line in text.splitlines(keepends=True):
        if phase == 1:
            m = re.fullmatch(r'      qcpo__mm_storel_epi64\(\(__m128i\*\) o(\d), &v4_(\d)\);\n', line)
            if m:
                c = int(m.group(1))
                assert c == int(m.group(2)) == 3 - done, (c, done)
                I = '(4 * g * OS + xt_al(%d, block_width, OS) + 3 * (BH - bh))' % c
                pure = loop_pure(lambda cc: '', None) + ['o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 8 <= %s' % (I, NOUT)]
                pure += ['xt_colok3(IN, IS, 4 * g + %d, BH - bh, 0, 12, R%d) == 1' % (cc, cc) for cc in range(4)]
                seps = ([PI_ARR] + BASEP + loop_junk() + [reg('v4_%d' % cc, 'R%d' % cc) for cc in range(4)] +
                        ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, 8)' % c,
                         'UCharArray::full(PO + %s + 8, %s - %s - 8, sublist(%s + 8, %s, %s))' % (I, NOUT, I, I, NOUT, cur)])
                res.append(cut(pure, seps, JL + ['R%d' % cc for cc in range(4)]))
                res.append(line)
                cur = 'xt_put(%s, %s, xt_cols(IN, IS, 4 * g + %d, BH - bh, 0, 8))' % (cur, I, c)
                done += 1
                continue
            res.append(line)
            if re.fullmatch(r'      o0 \+= 8;\n', line):
                phase = 2
                done = 0
            continue
        # phase 2: the u32 stores; the registers are converted one by one
        m = re.fullmatch(r'      unaligned_store_u32\(o(\d), \(uint32_t\) qcpv_h(\d+)\);\n', line)
        if m:
            c = int(m.group(1))
            assert c == 3 - done, (c, done)
            I = '(4 * g * OS + xt_al(%d, block_width, OS) + 3 * (BH - bh) + 8)' % c
            cs = [cc for cc in range(4) if cc >= c]       # converted columns (3 .. c)
            pure = loop_pure(lambda cc: ' + 8', None)
            pure += ['xt_colok3(IN, IS, 4 * g + %d, BH - bh, 8, 4, S%d) == 1' % (cc, cc) if cc >= c else 'xt_colok3(IN, IS, 4 * g + %d, BH - bh, 0, 12, R%d) == 1' % (cc, cc) for cc in range(4)]
            pure += ['qcpv_h%d == x86_mm_cvtsi128_si32(S%d)' % (5 + 3 - cc, cc) for cc in cs]
            pure += ['o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 4 <= %s' % (I, NOUT)]
            seps = ([PI_ARR] + BASEP + loop_junk() + [reg('qcpv_dup%d' % (1 + 3 - cc), 'D%d' % cc) for cc in cs] +
                    [reg('v4_%d' % cc, ('S%d' if cc >= c else 'R%d') % cc) for cc in range(4)] +
                    ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, 4)' % c,
                     'UCharArray::full(PO + %s + 4, %s - %s - 4, sublist(%s + 4, %s, %s))' % (I, NOUT, I, I, NOUT, cur)])
            exs = JL + ['R%d' % cc for cc in range(c)] + ['S%d' % cc for cc in cs] + ['D%d' % cc for cc in cs]
            res.append(cut(pure, seps, exs))
            res.append(line)
            cur = 'xt_put(%s, %s, xt_cols(IN, IS, 4 * g + %d, BH - bh, 8, 4))' % (cur, I, c)
            done += 1
            continue
        res.append(line)
        if re.fullmatch(r'      o0 \+= 4;\n', line):
            pure = loop_pure(lambda cc: ' + 12', None)
            pure += ['xt_colok3(IN, IS, 4 * g + %d, BH - bh, 8, 4, S%d) == 1' % (cc, cc) for cc in range(4)] + ['qcpv_h%d == x86_mm_cvtsi128_si32(S%d)' % (5 + 3 - cc, cc) for cc in range(4)]
            seps = ([PI_ARR] + BASEP + loop_junk() + [reg('qcpv_dup%d' % (1 + 3 - cc), 'D%d' % cc) for cc in range(4)] + [reg('v4_%d' % cc, 'S%d' % cc) for cc in range(4)] +
                    ['UCharArray::full(PO, %s, %s)' % (NOUT, cur)])
            exs = JL + ['S%d' % cc for cc in range(4)] + ['D%d' % cc for cc in range(4)]
            res.append(cut(pure, seps, exs))
    return ''.join(res)


CURG[0] = 'G3'
a = kernel.index('    for (; bh >= 4; bh -= 4) {\n')
b = kernel.index('    if (bh != 0) {\n')
kernel = kernel[:a] + loop_cuts(kernel[a:b]) + kernel[b:]

# ---------------------------------------------------------------- the tail (0 < bh < 4)
CURG[0] = 'G4'
TBASE = [FP, FRAME] + GP + ['0 < bh', 'bh < 4', 'bh <= BH', '(BH - bh) % 4 == 0']
IR0 = '(BH - bh)'
IR2 = '(BH - bh + 2 * (xt_min(1, bh - 1)))'


def iptr_t(r):
    if r == 1:
        return 'i1 == %s' % ul('PI + 12 * g + (BH - bh) * IS + xt_min(1, bh - 1) * IS')
    return 'i2 == %s' % ul('PI + 12 * g + (BH - bh) * IS + 2 * xt_doz(bh, 2) * IS')


def ldreg(r):
    ip = 'i%d' % r
    return reg('v%d' % r, 'x86_mm_loadu_si128_b(IN, ((size_t)%s - PI))' % ip)


# alias-of-input selects (bh <= 2: i2 = i0; bh < 2: i1 = i0)
TAIL_SELECTS = [('bh <= 2', 2, 0), ('bh < 2', 1, 0)]
for cond, k, src in TAIL_SELECTS:
    old = '      if (!!(%s)) {\n        i%d = i0;\n      }\n' % (cond, k)
    # after the select of i2 the row i1 is still plain; after the select of i1 both are final
    if k == 2:
        ps = TBASE + [iptr_loop(0, 'BH - bh'), 'i1 == %s' % ul('PI + 12 * g + (BH - bh) * IS + IS'), 'i2 == %s' % ul('PI + 12 * g + (BH - bh) * IS + 2 * xt_doz(bh, 2) * IS'),
                      'i3 == %s' % ul('PI + 12 * g + (BH - bh) * IS + 3 * IS')]
    else:
        ps = TBASE + [iptr_loop(0, 'BH - bh'), iptr_t(1), iptr_t(2), 'i3 == %s' % ul('PI + 12 * g + (BH - bh) * IS + 3 * IS')]
    ps += [optr(c, '3 * (BH - bh)') for c in range(4)]
    sub1(old, old + cut(ps, [PI_ARR] + BASEP + ['UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', IR0))], []))

TPURE = TBASE + [iptr_loop(0, 'BH - bh'), iptr_t(1), iptr_t(2), 'i3 == %s' % ul('PI + 12 * g + (BH - bh) * IS + 3 * IS')]
# junk registers of the tail: v0, v1, v2, v1_0..v1_3, qcpv_dup5, qcpv_dup6, v3_0..v3_2, qcpv_h9..h12
JT = (['A%d' % r for r in range(3)] + ['B%d' % r for r in range(4)] + ['E5', 'E6'] + ['C%d' % r for r in range(3)] + ['H%d' % r for r in range(9, 13)])


def tail_junk():
    r = [reg('v%d' % k, 'A%d' % k) for k in range(3)] + [reg('v1_%d' % k, 'B%d' % k) for k in range(4)]
    r += [reg('qcpv_dup5', 'E5'), reg('qcpv_dup6', 'E6')] + [reg('v3_%d' % k, 'C%d' % k) for k in range(3)] + [reg('qcpv_h%d' % k, 'H%d' % k) for k in range(9, 13)]
    return r


def tail_cut_pure(optr_adv, flags, scalars=()):
    ps = TPURE + [optr(c, '3 * (BH - bh) + %s' % optr_adv(c)) for c in range(4)] + list(flags) + list(scalars)
    return ps


# T0: after the network (v4_c registers hold the column data of the clamped rows; only the first 3 * bh bytes are meaningful)
def cflag(c, ir, off, ln, name):
    return 'xt_colok3(IN, IS, 4 * g + %d, %s, %d, %s, %s) == 1' % (c, ir, off, ln, name)


CURG[0] = 'G5'
T0pure = tail_cut_pure(lambda c: '0', [cflag(c, IR0, 0, '3 * bh', 'R%d' % c) for c in range(4)])
T0 = cut(T0pure, [PI_ARR] + BASEP + tail_junk() + [reg('v4_%d' % c, 'R%d' % c) for c in range(4)] + ['UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', IR0))],
         JT + ['R%d' % c for c in range(4)])


def tail_block2(text):
    """the (bh & 2) block: u32 stores (bytes 0..3), u16 stores (bytes 4, 5), then the registers are shifted by 6 bytes"""
    res = []
    cur = part('4 * g', IR0)
    stage = 1                 # 1: u32, 2: u16
    done = 0
    for line in text.splitlines(keepends=True):
        if stage == 1:
            m = re.fullmatch(r'        unaligned_store_u32\(o(\d), \(uint32_t\) qcpv_h(\d+)\);\n', line)
            if m:
                c = int(m.group(1))
                assert c == 3 - done, (c, done)
                I = '(4 * g * OS + xt_al(%d, block_width, OS) + 3 * (BH - bh))' % c
                scal = ['qcpv_h%d == x86_mm_cvtsi128_si32(R%d)' % (13 + done2, 3 - done2) for done2 in range(done + 1)]
                pure = tail_cut_pure(lambda cc: '0', [cflag(cc, IR0, 0, '3 * bh', 'R%d' % cc) for cc in range(4)], scal + ['2 <= bh', 'o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 4 <= %s' % (I, NOUT)])
                seps = ([PI_ARR] + BASEP + tail_junk() + [reg('v4_%d' % cc, 'R%d' % cc) for cc in range(4)] +
                        ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, 4)' % c,
                         'UCharArray::full(PO + %s + 4, %s - %s - 4, sublist(%s + 4, %s, %s))' % (I, NOUT, I, I, NOUT, cur)])
                res.append(cut(pure, seps, JT + ['R%d' % cc for cc in range(4)]))
                res.append(line)
                cur = 'xt_put(%s, %s, xt_cols(IN, IS, 4 * g + %d, BH - bh, 0, 4))' % (cur, I, c)
                done += 1
                continue
            res.append(line)
            if re.fullmatch(r'        o0 \+= 4;\n', line):
                stage = 2
                done = 0
            continue
        if stage == 2:
            m = re.fullmatch(r'        unaligned_store_u16\(o(\d), \(uint16_t\) qcpv_h(\d+)\);\n', line)
            if m:
                c = int(m.group(1))
                assert c == 3 - done, (c, done)
                I = '(4 * g * OS + xt_al(%d, block_width, OS) + 3 * (BH - bh) + 4)' % c
                scal = ['qcpv_h%d == x86_mm_cvtsi128_si32(R%d)' % (13 + k, 3 - k) for k in range(4)] + ['qcpv_h%d == x86_mm_extract_epi16(R%d, 2)' % (17 + k, 3 - k) for k in range(done + 1)]
                pure = tail_cut_pure(lambda cc: ' + 4', [cflag(cc, IR0, 0, '3 * bh', 'R%d' % cc) for cc in range(4)], scal + ['2 <= bh', 'o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 2 <= %s' % (I, NOUT)])
                seps = ([PI_ARR] + BASEP + tail_junk() + [reg('v4_%d' % cc, 'R%d' % cc) for cc in range(4)] +
                        ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, 2)' % c,
                         'UCharArray::full(PO + %s + 2, %s - %s - 2, sublist(%s + 2, %s, %s))' % (I, NOUT, I, I, NOUT, cur)])
                res.append(cut(pure, seps, JT + ['R%d' % cc for cc in range(4)]))
                res.append(line)
                cur = 'xt_put(%s, %s, xt_cols(IN, IS, 4 * g + %d, BH - bh, 4, 2))' % (cur, I, c)
                done += 1
                continue
            res.append(line)
            if re.fullmatch(r'        o0 \+= 2;\n', line):
                stage = 3
                scal = ['qcpv_h%d == x86_mm_cvtsi128_si32(R%d)' % (13 + k, 3 - k) for k in range(4)] + ['qcpv_h%d == x86_mm_extract_epi16(R%d, 2)' % (17 + k, 3 - k) for k in range(4)]
                pure = tail_cut_pure(lambda cc: ' + 6', [cflag(cc, IR0, 0, '3 * bh', 'R%d' % cc) for cc in range(4)], scal + ['2 <= bh'])
                seps = [PI_ARR] + BASEP + tail_junk() + [reg('v4_%d' % cc, 'R%d' % cc) for cc in range(4)] + ['UCharArray::full(PO, %s, %s)' % (NOUT, cur)]
                res.append(cut(pure, seps, JT + ['R%d' % cc for cc in range(4)]))
            continue
        res.append(line)
    return ''.join(res), cur


def tail_block1(text, cur_in):
    res = []
    cur = cur_in
    stage = 1                 # 1: u16 stores, 2: u8 stores
    done = 0
    OFF = '3 * ' + IR2
    for line in text.splitlines(keepends=True):
        if stage == 1:
            m = re.fullmatch(r'        unaligned_store_u16\(o(\d), \(uint16_t\) qcpv_h(\d+)\);\n', line)
            if m:
                c = int(m.group(1))
                assert c == 3 - done, (c, done)
                I = '(4 * g * OS + xt_al(%d, block_width, OS) + %s)' % (c, OFF)
                scal = ['qcpv_h%d == x86_mm_cvtsi128_si32(Q%d)' % (21 + k, 3 - k) for k in range(done + 1)]
                pure = tail_cut_pure(lambda cc: ' + 6 * (xt_min(1, bh - 1))', [cflag(cc, IR2, 0, '3', 'Q%d' % cc) for cc in range(4)], scal + ['bh - 2 * xt_min(1, bh - 1) == 1', 'o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 2 <= %s' % (I, NOUT)])
                seps = ([PI_ARR] + BASEP + tail_junk() + [reg('v4_%d' % cc, 'Q%d' % cc) for cc in range(4)] +
                        ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o%d, 2)' % c,
                         'UCharArray::full(PO + %s + 2, %s - %s - 2, sublist(%s + 2, %s, %s))' % (I, NOUT, I, I, NOUT, cur)])
                res.append(cut(pure, seps, JT + ['Q%d' % cc for cc in range(4)]))
                res.append(line)
                cur = 'xt_put(%s, %s, xt_cols(IN, IS, 4 * g + %d, %s, 0, 2))' % (cur, I, c, IR2)
                done += 1
                continue
            res.append(line)
            if re.fullmatch(r'        o0 \+= 2;\n', line):
                stage = 2
                done = 0
            continue
        m = re.fullmatch(r'        \*\(\(uint8_t\*\) o(\d)\) = \(uint8_t\) qcpo__mm_cvtsi128_si32\(&qcpv_h(\d+)\);\n', line)
        if m:
            c = int(m.group(1))
            assert c == 3 - done, (c, done)
            I = '(4 * g * OS + xt_al(%d, block_width, OS) + %s + 2)' % (c, OFF)
            scal = ['qcpv_h%d == x86_mm_cvtsi128_si32(Q%d)' % (21 + k, 3 - k) for k in range(4)]
            pure = tail_cut_pure(lambda cc: ' + 6 * (xt_min(1, bh - 1)) + 2', [cflag(cc, IR2, 0, '3', 'Q%d' % cc) for cc in range(4)], scal + ['bh - 2 * xt_min(1, bh - 1) == 1', 'o%d == PO + %s' % (c, I), '0 <= %s' % I, '%s + 1 <= %s' % (I, NOUT)])
            seps = ([PI_ARR] + BASEP + tail_junk() + [reg('qcpv_h%d' % (25 + k), 'x86_mm_bsrli_si128(Q%d, 2)' % (3 - k)) for k in range(done + 1)] + [reg('v4_%d' % cc, 'Q%d' % cc) for cc in range(4)] +
                    ['UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'undef_data_at(o%d, unsigned char)' % c,
                     'UCharArray::full(PO + %s + 1, %s - %s - 1, sublist(%s + 1, %s, %s))' % (I, NOUT, I, I, NOUT, cur)])
            res.append(cut(pure, seps, JT + ['Q%d' % cc for cc in range(4)]))
            res.append(line)
            cur = 'xt_put(%s, %s, xt_cols(IN, IS, 4 * g + %d, %s, 2, 1))' % (cur, I, c, IR2)
            done += 1
            continue
        res.append(line)
        if re.fullmatch(r'        o0 \+= 1;\n', line):
            scal = ['qcpv_h%d == x86_mm_cvtsi128_si32(Q%d)' % (21 + k, 3 - k) for k in range(4)]
            pure = tail_cut_pure(lambda cc: ' + 6 * (xt_min(1, bh - 1)) + 3', [cflag(cc, IR2, 0, '3', 'Q%d' % cc) for cc in range(4)], scal + ['bh - 2 * xt_min(1, bh - 1) == 1'])
            seps = ([PI_ARR] + BASEP + tail_junk() + [reg('qcpv_h%d' % (25 + k), 'x86_mm_bsrli_si128(Q%d, 2)' % (3 - k)) for k in range(4)] + [reg('v4_%d' % cc, 'Q%d' % cc) for cc in range(4)] +
                    ['UCharArray::full(PO, %s, %s)' % (NOUT, cur)])
            res.append(cut(pure, seps, JT + ['Q%d' % cc for cc in range(4)]))
    return ''.join(res), cur


i2 = kernel.index('      if (bh & 2) {\n')
i1 = kernel.index('      if (bh & 1) {\n')
iend = kernel.index('    i0 = (const uint8_t*) ((uintptr_t) i0 + input_reset);\n')
head = kernel[:i2]
s2, cur2 = tail_block2(kernel[i2:i1])
s1, cur1 = tail_block1(kernel[i1:iend], part('4 * g', IR2))
assert s1.endswith('      }\n    }\n'), repr(s1[-60:])
print('tail block cur2 =', cur2[:80])
T1pure = tail_cut_pure(lambda cc: ' + 6 * (xt_min(1, bh - 1))', [cflag(cc, IR2, 0, '3 * (bh - 2 * xt_min(1, bh - 1))', 'Q%d' % cc) for cc in range(4)])
T1 = cut(T1pure, [PI_ARR] + BASEP + tail_junk() + [reg('v4_%d' % cc, 'Q%d' % cc) for cc in range(4)] + ['UCharArray::full(PO, %s, %s)' % (NOUT, part('4 * g', IR2))],
         JT + ['Q%d' % cc for cc in range(4)])
Mpure = [FP, FRAME] + GP + ['0 <= bh', 'bh < 4', 'bh <= BH', '(BH - bh) % 4 == 0', iptr_loop(0, 'BH - bh')]
Mpure += [optr(c, '3 * BH') for c in range(4)]
Mpure += ['i1 == I1', 'i2 == I2', 'i3 == I3']
M = G('/*@ Assert exists (g : Z) (I1 : Z) (I2 : Z) (I3 : Z), ' + ' && '.join(Mpure) + ' && ' + heap(part('4 * g', 'BH')) + ' * ' + ' * '.join(POSARR + VPERM) + ' */\n', 'G6')
kernel = head + T0 + s2 + T1 + s1 + M + kernel[iend:]

# ---------------------------------------------------------------- helpers with contracts, the unit
helpers_c = helpers
helpers_c = helpers_c.replace('inline static size_t doz(size_t a, size_t b) {',
                              'inline static size_t doz(size_t a, size_t b)\n/*@ Require emp\n    Ensure __return == xt_doz(a@pre, b@pre) */\n{', 1)
helpers_c = helpers_c.replace('inline static size_t round_down_po2(size_t n, size_t q) {',
                              'inline static size_t round_down_po2(size_t n, size_t q)\n/*@ Require q == 4 && emp\n    Ensure __return == xt_rd(n@pre, q@pre) */\n{', 1)

lib_x86 = (LIB / 'x86/x86_contracts.h').read_text()
lib_common = (LIB / 'common/common_contracts.h').read_text()
shim = '\n#define VEKTO_X86_BYTES_UCHAR\n#define VEKTO_COMMON_BYTES_UCHAR\n'
assume = ('/* alignment premise of an `aligned(N)` local array (rule tool R64 side file): the compiler honours the attribute; not proved */\n'
          'void qcp_assume_aligned(void *p, unsigned long long n)\n/*@ Require emp\n    Ensure p@pre % n@pre == 0 && emp */;\n')
decls = r'''
/*@ Import Coq Require Import XtLib.XtBaseE */
/*@ Import Coq Require Import XtLib.XtDefs */
/*@ Import Coq Require Import XtLib.XtX86 */
/*@ Import Coq Require Import XtLib.XtX86Prof */
/*@ Import Coq Require Import XtLibG24.XtX24Defs */
/*@ Extern Coq (xt_nin_rows : Z -> Z -> Z -> Z)
               (xt_last24 : Z -> Z)
               (xt_nout : Z -> Z -> Z -> Z -> Z)
               (xt_strideok_all : Z -> Z -> Z -> Z -> Z)
               (xt_bytes : list Z -> Z)
               (xt_doz : Z -> Z -> Z)
               (xt_rd : Z -> Z -> Z)
               (xt_al : Z -> Z -> Z -> Z)
               (xt_colok3 : list Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z)
               (xt_min : Z -> Z -> Z)
               (xt_s4 : list Z -> list Z)
               (xt_s2 : list Z -> list Z)
               (xt_e2 : list Z -> Z -> list Z)
               (xt_s1 : list Z -> Z)
               (xt_one : Z -> list Z)
               (xt_cols : list Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_pos0 : list Z) (xt_pos1 : list Z) (xt_pos2 : list Z) (xt_pos3 : list Z) (xt_pos4 : list Z) (xt_pos5 : list Z)
               (xt_put : list Z -> Z -> list Z -> list Z)
               (xt_part : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (Zlength : {A} -> list A -> Z) */
'''
pre2 = pre
for t in ('typedef unsigned long long size_t;\n', 'typedef unsigned long long uintptr_t;\n',
          'typedef struct __m128i { unsigned int s[4]; } __m128i;\n', 'typedef __m128i __m128i_u;\n',
          'typedef unsigned short uint16_t;\n', 'typedef unsigned int uint32_t;\n'):
    pre2 = pre2.replace(t, '', 1)
unit = shim + lib_x86 + '\n' + lib_common + '\n' + assume + decls + '/*@ include strategies "xt_x86.strategies" */\n' + pre2 + helpers_c + kernel
out.write_text(unit)
print('wrote', out, len(unit))
