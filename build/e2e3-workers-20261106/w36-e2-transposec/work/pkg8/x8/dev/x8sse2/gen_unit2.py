#!/usr/bin/env python3
"""Annotate the lowered x8 SSE2 16x16 reuse-mov source (only comments are added) and assemble the QCP unit.
usage: gen_unit.py <out.c> [--stage 1]
input : lowered/unit-sse2.normalized.c (rule tool, --isa x86 --preprocessed --do-while-normalise; x8/shim/include-x86).
Stage 1 (development): the 16-row main loop and the outer loop only; the tail (bh != 0) is cut off and the contract requires BH % 16 == 0."""
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = Path(os.environ.get('XT_LIB', '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.3'))
out = Path(sys.argv[1])
STAGE = int(sys.argv[sys.argv.index('--stage') + 1]) if '--stage' in sys.argv else 2

full = (HERE / 'lowered/unit-sse2.normalized.c').read_text()
pre = full[:full.index('inline static size_t min')]
body = full[full.index('inline static size_t min'):]
KNAME = 'xnn_x8_transposec_ukernel__16x16_reuse_mov_sse2'
kstart = body.index('void %s(' % KNAME)
helpers, kernel = body[:kstart], body[kstart:]


def ul(x):
    return 'unsigned_last_nbits(%s, 64)' % x


NIN = 'xt_nin_rows(BH, IS, xt_last16(1, BW))'
NOUT = 'xt_nout(1, BW, BH, OS)'
W64 = '18446744073709551615'
FP = ('1 <= BW && 1 <= BH && xt_strideok(1, BW, BH, OS) == 1 && xt_strideok(1, BH, BW, IS) == 1 && 0 <= IS && IS <= %s && 0 <= OS && OS <= %s && '
      '0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s && Zlength(IN) == %s && Zlength(OLD) == %s && xt_bytes(IN) == 1'
      % (W64, W64, NIN, W64, NIN, NOUT, W64, NIN, NOUT))
FRAME = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_height == BH && tile_height == 16 && tile_width == 16 && tile_hbytes == 16 && tile_wbytes == 16 && '
         'input_reset == ' + ul('16 - xt_rd(BH, 16) * IS') + ' && output_reset == ' + ul('16 * OS - xt_rd(BH, 2) - 16') + ' && minus_output_stride == ' + ul('-OS'))
FP_FULL, FRAME_FULL = FP, FRAME
FP = 'xt8_fp(BW, BH, IS, OS, PI, PO, IN, OLD) == 1'
FRAME = 'xt8_fr(input, output, input_stride, output_stride, block_height, tile_height, tile_width, tile_hbytes, tile_wbytes, input_reset, output_reset, minus_output_stride, PI, PO, IS, OS, BH) == 1'
GP = ['0 <= g', '16 * g < BW', 'block_width == BW - 16 * g']


def heap(p):
    return 'UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, %s)' % (NIN, NOUT, p)


def part(jm, ir):
    return 'xt_part(1, 16, IN, OLD, BW, BH, IS, OS, %s, %s)' % (jm, ir)


S1 = STAGE == 1
CONTRACT_REQ_EXTRA = ' && BH % 16 == 0' if S1 else ''
contract = ('\n/*@ With (IN : list Z) (OLD : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z)\n'
            '    Require input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH &&\n'
            '            1 <= BW && 1 <= BH && xt_strideok(1, BW, BH, OS) == 1 && xt_strideok(1, BH, BW, IS) == 1 &&\n'
            '            0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s%s &&\n'
            '            UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, OLD)\n'
            '    Ensure UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, xt_result(1, IN, OLD, BW, BH, IS, OS)) */\n'
            % (NIN, W64, NIN, NOUT, W64, CONTRACT_REQ_EXTRA, NIN, NOUT, NIN, NOUT))
m = re.search(r'(void %s\([^)]*\))\s*\{' % KNAME, kernel)
kernel = kernel[:m.end(1)] + contract + '{' + kernel[m.end():]


def sub1(old, new):
    global kernel
    assert kernel.count(old) == 1, old
    kernel = kernel.replace(old, new)


def cut(pure, seps, exs):
    return '/*@ Assert exists (g : Z)' + ''.join(' (%s : list Z)' % e for e in exs) + ', ' + ' && '.join(pure) + ' && ' + ' * '.join(seps) + ' */\n'


entry0 = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH && ' + FP + CONTRACT_REQ_EXTRA + ' && ' + heap('OLD'))
sub1('  ((void) 0);\n  ((void) 0);\n  const size_t tile_height = 16;', '  /*@ Assert ' + entry0 + ' */\n  ((void) 0);\n  ((void) 0);\n  const size_t tile_height = 16;')
BHP = ['BH % 16 == 0'] if S1 else []
outer = ('exists g, ' + ' && '.join([FP, FRAME] + GP + BHP + ['i0 == ' + ul('PI + 16 * g'), 'o == ' + ul('PO + 16 * g * OS - 16')]) + ' && ' + heap(part('16 * g', '0')))
sub1('  while (1) {\n', '  /*@ Inv ' + outer + ' */\n  while (1) {\n')
REMF = ['rem == xt_min(BW - 16 * g - 1, 15)', 'oN_stride == ' + ul('rem * OS'), 'oN_offset == ' + ul('rem * OS + 16')]
row = ('exists g, ' + ' && '.join([FP, FRAME] + GP + BHP + REMF + ['0 <= bh', 'bh <= BH', '(BH - bh) % 16 == 0', 'i0 == ' + ul('PI + 16 * g + (BH - bh) * IS'),
                                                              'o == ' + ul('PO + 16 * g * OS + (BH - bh) - 16')]) + ' && ' + heap(part('16 * g', 'BH - bh')))
sub1('    size_t bh = block_height;\n    for (; bh >= 16; bh -= 16) {',
     '    size_t bh = block_height;\n    /*@ Inv ' + row + ' */\n    for (; bh >= 16; bh -= 16) {')
kernel = re.sub(r'(qcpo__mm_loadu_si128\(&v4_(\d+), \(const __m128i\*\) (\w+)\));',
                lambda mm: mm.group(1) + ' /*@ where b = PI, n = %s, T = IN, i = ((BW - block_width) + (BH - bh) * IS + %s * IS) */;' % (NIN, mm.group(2)), kernel)


# ---------------------------------------------------------------- the register file and the store cuts of the 16-row loop
def LD(r):
    return 'x86_mm_loadu_si128_b(IN, (BW - block_width) + (BH - bh) * IS + %d * IS)' % r


LDS = ', '.join(LD(r) for r in range(16))


def NW(k):
    return 'xt_nwM(IN, 16 * g, BH - bh, IS, %d)' % k


JUNK = ['J%d_%d' % (s, r) for s in (4, 3, 2, 1) for r in range(16)]


def regs():
    items = ['UIntArray::full(v%d_%d.s, 4, J%d_%d)' % (s, r, s, r) for s in (4, 3, 2, 1) for r in range(16)]
    items += ['UIntArray::full(v0_%d.s, 4, %s)' % (k, NW(k)) for k in range(16)]
    return items


def win(k):
    return '(16 * g * OS + xt_min(%d, rem) * OS + (BH - bh))' % k


def store_expr(j):
    return 'x86_store_bytes_u(%s, 16)' % NW(j)


def loop_pure():
    return [FP, FRAME] + GP + BHP + REMF + ['16 <= bh', 'bh <= BH', '(BH - bh) % 16 == 0', 'i0 == ' + ul('PI + 16 * g + (BH - bh) * IS + 16 * IS')]


def store_cut(k):
    cur = 'xt_pcM(IN, OLD, BW, BH, IS, OS, g, BH - bh, rem, %d)' % (15 - k)
    I = win(k)
    pure = loop_pure() + ['o == PO + %s' % I, '0 <= %s' % I, '%s + 16 <= %s' % (I, NOUT)]
    if k < 15:
        pure.append('oN == ' + ul('PO + %s - OS' % win(k + 1)))
    seps = [UC for UC in ['UCharArray::full(PI, %s, IN)' % NIN]] + regs() + [
        'UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o, 16)',
        'UCharArray::full(PO + %s + 16, %s - %s - 16, sublist(%s + 16, %s, %s))' % (I, NOUT, I, I, NOUT, cur)]
    return cut(pure, seps, JUNK)


a = kernel.index('      o = (uint8_t*) ((uintptr_t) o + oN_offset);\n')
b = kernel.index('    }\n    o = (uint8_t*) ((uintptr_t) o + tile_hbytes);\n')
seg = kernel[a:b]
res = []
for line in seg.splitlines(keepends=True):
    mm = re.fullmatch(r'      qcpo__mm_storeu_si128\(\(__m128i\*\) o, &v0_(\d+)\);\n', line)
    if mm:
        res.append(store_cut(int(mm.group(1))))
    res.append(line)
kernel = kernel[:a] + ''.join(res) + kernel[b:]

# ---------------------------------------------------------------- stage 1: the tail is cut off
if S1:
    t0 = kernel.index('    if (bh != 0) {\n')
    t1 = kernel.index('    i0 = (const uint8_t*) ((uintptr_t) i0 + input_reset);\n')
    kernel = kernel[:t0] + kernel[t1:]


# ---------------------------------------------------------------- stage 2: the tail (bh = 1 .. 15 rows)
B8, B4, B2, B1 = '(bh & 8)', '(bh & 4)', '(bh & 2)', '(bh & 1)'
BHT = ['0 < bh', 'bh < 16', 'bh <= BH', '(BH - bh) % 16 == 0']
TP = [FP, FRAME] + GP + REMF + BHT + ['i0 == ' + ul('PI + 16 * g + (BH - bh) * IS')]
IPT = ['i%d == PI + 16 * g + (BH - bh) * IS + xt_min(%d, bh - 1) * IS' % (r, r) for r in range(1, 15)]
IR = {8: 'BH - bh', 4: 'BH - bh + ' + B8, 2: 'BH - bh + ' + B8 + ' + ' + B4, 1: 'BH - bh + ' + B8 + ' + ' + B4 + ' + ' + B2}
BITS = {8: '', 4: ', ' + B8, 2: ', ' + B8 + ', ' + B4, 1: ', ' + B8 + ', ' + B4 + ', ' + B2}
LEN = {8: 8, 4: 4, 2: 2, 1: 1}
U = 'J4_15'


def rg(s, c):
    # register v0_c while the block s runs (the state left by the earlier blocks)
    return {8: 'xt_rg0(IN, 16 * g, BH - bh, IS, bh, %s, %d)', 4: 'xt_rg1(IN, 16 * g, BH - bh, IS, bh, %s%s, %d)', 2: 'xt_rg2(IN, 16 * g, BH - bh, IS, bh, %s%s, %d)', 1: 'xt_rg3(IN, 16 * g, BH - bh, IS, bh, %s%s, %d)'}[s] % ((U, c) if s == 8 else (U, BITS[s], c))


def rg_after(s, c):
    # register v0_c after block s has run (= the state for block s // 2)
    nxt = {8: 4, 4: 2, 2: 1}
    if s == 1:
        return rg(1, c)
    return rg(nxt[s], c)


def jregs():
    return ['UIntArray::full(v%d_%d.s, 4, J%d_%d)' % (t, r, t, r) for t in (4, 3, 2, 1) for r in range(16)]


def twin(sblk, k):
    return '(16 * g * OS + xt_min(%d, rem) * OS + (%s))' % (k, IR[sblk])


def pcT(sblk, n):
    return {8: 'xt_pcT8(IN, OLD, BW, BH, IS, OS, g, bh, %s, rem, %d)' % (U, n),
            4: 'xt_pcT4(IN, OLD, BW, BH, IS, OS, g, bh, %s, %s, rem, %d)' % (U, B8, n),
            2: 'xt_pcT2(IN, OLD, BW, BH, IS, OS, g, bh, %s, %s, %s, rem, %d)' % (U, B8, B4, n),
            1: 'xt_pcT1(IN, OLD, BW, BH, IS, OS, g, bh, %s, %s, %s, %s, rem, %d)' % (U, B8, B4, B2, n)}[sblk]


def tail_cut(sblk, k):
    cur = pcT(sblk, 15 - k)
    I = twin(sblk, k)
    L = LEN[sblk]
    pure = TP + IPT + ['o == PO + %s' % I, '0 <= %s' % I, '%s + %d <= %s' % (I, L, NOUT)]
    if k < 15:
        pure.append('oN == ' + ul('PO + %s - OS' % twin(sblk, k + 1)))
    if True:
        # every cut of the block carries the branch condition (QCP forgets path conditions at an Assert) so that the merge after the block can use it
        pure.append('%s != 0' % {8: B8, 4: B4, 2: B2, 1: B1}[sblk])
    if sblk in (4, 2):
        off = 0 if sblk == 4 else 16
        for j in range(1, 15 - k + 1):
            pure.append('qcpv_h%d == x86_mm_cvtsi128_si32(%s)' % (j + off, rg(sblk, 16 - j)))
    win = 'UCharArray::undef_full(o, %d)' % L if sblk != 1 else 'undef_data_at(o, unsigned char)'
    seps = ['UCharArray::full(PI, %s, IN)' % NIN] + jregs() + ['UIntArray::full(v0_%d.s, 4, %s)' % (c, rg(sblk, c)) for c in range(16)] + [
        'UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), win,
        'UCharArray::full(PO + %s + %d, %s - %s - %d, sublist(%s + %d, %s, %s))' % (I, L, NOUT, I, L, I, L, NOUT, cur)]
    return cut(pure, seps, JUNK)


def tail_merge(sblk):
    # after block sblk: the output holds the rows of the blocks up to sblk, the registers are in the state of the next block
    rows = IR[sblk] + ' + ' + {8: B8, 4: B4, 2: B2, 1: B1}[sblk]
    pure = TP + IPT + ['o == PO + 16 * g * OS + (%s)' % IR[sblk] + (' + ' + {8: B8, 4: B4, 2: B2, 1: '0'}[sblk] if sblk != 1 else '')]
    seps = ['UCharArray::full(PI, %s, IN)' % NIN] + jregs() + ['UIntArray::full(v0_%d.s, 4, %s)' % (c, rg_after(sblk, c)) for c in range(16)] + [
        'UCharArray::full(PO, %s, %s)' % (NOUT, part('16 * g', rows))]
    return cut(pure, seps, JUNK)


def load_merge(r):
    pure = TP + ['o == PO + 16 * g * OS + (BH - bh)'] + IPT[:r]
    seps = ['UCharArray::full(PI, %s, IN)' % NIN] + ['UIntArray::full(v4_%d.s, 4, xt_LD(IN, 16 * g, BH - bh, IS, xt_min(%d, bh - 1)))' % (t, t) for t in range(r)] + [
        'UCharArray::full(PO, %s, %s)' % (NOUT, part('16 * g', 'BH - bh'))]
    return '/*@ Assert exists (g : Z), ' + ' && '.join(pure) + ' && ' + ' * '.join(seps) + ' */\n'


def end_merge():
    pure = [FP, FRAME] + GP + REMF + ['0 <= bh', 'bh < 16', 'bh <= BH', '(BH - bh) % 16 == 0', 'i0 == ' + ul('PI + 16 * g + (BH - bh) * IS'), 'o == PO + 16 * g * OS + BH - %s' % B1]
    return '/*@ Assert exists (g : Z), ' + ' && '.join(pure) + ' && ' + heap(part('16 * g', 'BH')) + ' */\n'


if not S1:
    t0 = kernel.index('    if (bh != 0) {\n')
    t1 = kernel.index('    i0 = (const uint8_t*) ((uintptr_t) i0 + input_reset);\n')
    tail = kernel[t0:t1]
    tail = re.sub(r'\(\(BW - block_width\) \+ \(BH - bh\) \* IS \+ (\d+) \* IS\) \*/', lambda mm: '((BW - block_width) + (BH - bh) * IS + xt_min(%s, bh - 1) * IS) */' % mm.group(1), tail)
    # (a) merge assertions after the 14 clamp-ifs of the loads
    for r in range(1, 15):
        pat = re.compile(r'(      if \(!!\(bh <=? %d\)\) \{\n        i%d = i%d;\n      \}\n)' % (r + (0 if r % 2 == 1 else 0), r, r - 1))
    # the conditions are `bh < r+1` for odd r and `bh <= r` for even r
    for r in range(1, 15):
        cond = 'bh < %d' % (r + 1) if r % 2 == 1 else 'bh <= %d' % r
        blk = '      if (!!(%s)) {\n        i%d = i%d;\n      }\n' % (cond, r, r - 1)
        assert tail.count(blk) == 1, blk
        tail = tail.replace(blk, blk + load_merge(r))
    # (b) the store cuts and the merge assertions of the four blocks
    pats = {8: r'        qcpo__mm_storel_epi64\(\(__m128i\*\) o, &v0_(\d+)\);\n',
            4: r'        const int qcpv_h\d+ = qcpo__mm_cvtsi128_si32\(&v0_(\d+)\);\n        unaligned_store_u32\(o, \(uint32_t\) qcpv_h\d+\);\n',
            2: r'        const int qcpv_h\d+ = qcpo__mm_cvtsi128_si32\(&v0_(\d+)\);\n        unaligned_store_u16\(o, \(uint16_t\) qcpv_h\d+\);\n',
            1: r'        \*o = \(uint8_t\) qcpo__mm_cvtsi128_si32\(&v0_(\d+)\);\n'}
    for sblk in (8, 4, 2, 1):
        start = tail.index('      if (bh & %d) {\n' % sblk)
        nxt = '      if (bh & %d) {\n' % (sblk // 2) if sblk > 1 else None
        end = tail.index(nxt) if nxt else len(tail)
        seg = tail[start:end]
        seg2 = re.sub(pats[sblk], lambda mm: tail_cut(sblk, int(mm.group(1))) + mm.group(0), seg)
        if sblk == 1:
            # the segment ends with "      }\n    }\n" (end of the block and of `if (bh != 0)`)
            assert seg2.endswith('      }\n    }\n'), seg2[-60:]
            seg2 = seg2[:-len('    }\n')] + tail_merge(1) + '    }\n' + end_merge()
        else:
            assert seg2.endswith('      }\n'), seg2[-60:]
            seg2 = seg2 + tail_merge(sblk)
        tail = tail[:start] + seg2 + tail[end:]
    kernel = kernel[:t0] + tail + kernel[t1:]

lib_x86 = (LIB / 'x86/x86_contracts.h').read_text()
lib_common = (LIB / 'common/common_contracts.h').read_text()
shim = '\n#define VEKTO_X86_BYTES_UCHAR\n#define VEKTO_COMMON_BYTES_UCHAR\n'
decls = r'''
/*@ Import Coq Require Import XtLib.XtBaseE */
/*@ Import Coq Require Import XtLib.XtDefs */
/*@ Import Coq Require Import XtLib.XtX86 */
/*@ Import Coq Require Import XtLib.XtX86Prof */
/*@ Import Coq Require Import XtLibG8.XtX8Net */
/*@ Import Coq Require Import XtLibG8.XtX8Fp */
/*@ Import Coq Require Import XtLibG8.XtX8Sh */
/*@ Import Coq Require Import XtLibG8.XtX8Tl */
/*@ Extern Coq (xt_nin_rows : Z -> Z -> Z -> Z)
               (xt_last16 : Z -> Z -> Z)
               (xt_nout : Z -> Z -> Z -> Z -> Z)
               (xt_strideok : Z -> Z -> Z -> Z -> Z)
               (xt_bytes : list Z -> Z)
               (xt_doz : Z -> Z -> Z)
               (xt_rd : Z -> Z -> Z)
               (xt_min : Z -> Z -> Z)
               (xt8_fp : Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Z)
               (xt8_fr : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
               (xt_nw : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> list Z)
               (xt_put : list Z -> Z -> list Z -> list Z)
               (xt_nwM : list Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_LD : list Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_rg0 : list Z -> Z -> Z -> Z -> Z -> list Z -> Z -> list Z)
               (xt_rg1 : list Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> list Z)
               (xt_rg2 : list Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> list Z)
               (xt_rg3 : list Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_pcT8 : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> list Z)
               (xt_pcT4 : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> list Z)
               (xt_pcT2 : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_pcT1 : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_pcM : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_part : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (Zlength : {A} -> list A -> Z) */
'''
pre2 = pre
for t in ('typedef unsigned long long size_t;\n', 'typedef unsigned long long uintptr_t;\n', 'typedef struct __m128i { unsigned int s[4]; } __m128i;\n', 'typedef __m128i __m128i_u;\n',
          'typedef unsigned short uint16_t;\n', 'typedef unsigned int uint32_t;\n'):
    pre2 = pre2.replace(t, '', 1)
helpers_c = helpers
helpers_c = helpers_c.replace('inline static size_t min(size_t a, size_t b) {', 'inline static size_t min(size_t a, size_t b)\n/*@ Require emp\n    Ensure __return == xt_min(a@pre, b@pre) */\n{', 1)
helpers_c = helpers_c.replace('inline static size_t doz(size_t a, size_t b) {', 'inline static size_t doz(size_t a, size_t b)\n/*@ Require emp\n    Ensure __return == xt_doz(a@pre, b@pre) */\n{', 1)
helpers_c = helpers_c.replace('inline static size_t round_down_po2(size_t n, size_t q) {',
                              'inline static size_t round_down_po2(size_t n, size_t q)\n/*@ Require (q - 2) * (q - 16) == 0 && 2 <= q && q <= 16 && emp\n    Ensure __return == xt_rd(n@pre, q@pre) */\n{', 1)
unit = shim + lib_x86 + '\n' + lib_common + '\n' + decls + '/*@ include strategies "xt_x86.strategies" */\n' + pre2 + helpers_c + kernel
out.write_text(unit)
print('wrote', out, len(unit))
