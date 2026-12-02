#!/usr/bin/env python3
"""Annotate the lowered x16 RVV target (only comments are added) and assemble the QCP unit.
usage: gen_unit.py <vlen> <out.c> [--cuts]"""
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBDIR = Path(os.environ.get('XT_LIB', '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.2')) / 'rvv'
vlen = int(sys.argv[1])
out = Path(sys.argv[2])
N = vlen // 64

src = (HERE / 'lowered/x64-transposec-vlx4-rvv.lowered.c').read_text()
src = src[src.index('void xnn_x64_transposec_ukernel__vlx4_rvv('):]


def ul(x):
    return 'unsigned_last_nbits(%s, 64)' % x


NIN = 'xt_nin_rows(BH, IS, 8 * BW)'
NOUT = 'xt_nout(8, BW, BH, OS)'
W64 = '18446744073709551615'
FP = ('1 <= BW && 1 <= BH && xt_strideok(8, BW, BH, OS) == 1 && xt_strideok(8, BH, BW, IS) == 1 && 0 <= IS && IS <= %s && 0 <= OS && OS <= %s && '
      '0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s && Zlength(IN) == %s && Zlength(OLD) == %s && xt_bytes(IN) == 1 && vsl_ok(%d, vf)'
      % (W64, W64, NIN, W64, NIN, NOUT, W64, NIN, NOUT, N))
FRAME = 'input_stride == IS && output_stride == OS && block_height == BH && tile_width == 4 && tile_wbytes == 32'


def heap(part):
    return 'UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, %s)' % (NIN, NOUT, part)


def part(jm, ir):
    return 'xt_part(8, 4, IN, OLD, BW, BH, IS, OS, %s, %s)' % (jm, ir)


def outer_inv():
    return ('exists G, ' + ' && '.join([FP, FRAME, '1 <= G', '4 * (G - 1) < BW', 'block_width == xt_doz(BW, 4 * G)',
                                        'input == ' + ul('PI + 32 * G'), 'output == ' + ul('PO + 4 * G * OS')]) + ' && ' + heap(part('4 * G', '0')))


def row_inv():
    return ('exists g, ' + ' && '.join([FP, FRAME, '0 <= g', '4 * g < BW', 'block_width == BW - 4 * g', '0 <= bh', 'bh <= BH',
                                        'input == ' + ul('PI + 32 * g'), 'output == ' + ul('PO + 4 * g * OS'),
                                        'i0 == ' + ul('PI + 32 * g + (BH - bh) * IS'),
                                        'o0 == ' + ul('PO + 4 * g * OS') + ' + 8 * (BH - bh)',
                                        'o1 == ' + ul('PO + (4 * g + 1) * OS') + ' + 8 * (BH - bh)',
                                        'o2 == ' + ul('PO + (4 * g + 2) * OS') + ' + 8 * (BH - bh)',
                                        'o3 == ' + ul('PO + (4 * g + 3) * OS') + ' + 8 * (BH - bh)']) + ' && ' + heap(part('4 * g', 'BH - bh')))


contract = ('\n/*@ With (IN : list Z) (OLD : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z) (vf : Z -> Z)\n'
            '    Require input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH &&\n'
            '            1 <= BW && 1 <= BH && xt_strideok(8, BW, BH, OS) == 1 && xt_strideok(8, BH, BW, IS) == 1 && vsl_ok(%d, vf) &&\n'
            '            0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s &&\n'
            '            UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, OLD)\n'
            '    Ensure UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, xt_result(8, IN, OLD, BW, BH, IS, OS)) */\n'
            % (N, NIN, W64, NIN, NOUT, W64, NIN, NOUT, NIN, NOUT))
m = re.search(r'(void xnn_x64_transposec_ukernel__vlx4_rvv\([^)]*\)) XNN_OOB_READS\s*\{', src)
src = src[:m.end() - 1] + contract + '{' + src[m.end():]


import os
if os.environ.get('PROBE_CASES'):      # DIAGNOSTIC ONLY (not a package unit): drop switch cases not listed
    keep = os.environ['PROBE_CASES'].split(',')
    for n in '4321':
        if n not in keep:
            src, c = re.subn(r'        case %s: \{\n.*?\n        \}\n' % n, '', src, flags=re.S)
            assert c == 1
def sub1(old, new):
    global src
    assert src.count(old) == 1, old
    src = src.replace(old, new)


entry0 = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH && ' +
          ' && '.join([FP]) + ' && ' + heap('OLD'))
sub1('  assert(block_width == 1', '  /*@ Assert ' + entry0 + ' */\n  assert(block_width == 1')
sub1('  const size_t tile_width = 4;\n  const size_t tile_wbytes = tile_width * sizeof(uint64_t);\n',
     '  const size_t tile_width = 4;\n  const size_t tile_wbytes = tile_width * sizeof(uint64_t);\n')
sub1('    block_width = doz(block_width, tile_width);\n  } while (block_width != 0);',
     '    block_width = doz(block_width, tile_width);\n  }\n  /*@ Inv ' + outer_inv() + ' */\n  while (block_width != 0);')
sub1('    while (bh != 0) {', '    /*@ Inv ' + row_inv() + ' */\n    while (bh != 0) {')
sub1('__riscv_vsetvl_e64m1(bh);', '__riscv_vsetvl_e64m1(bh) /*@ where vf = vf */;')
# where-clauses on the strided loads
src = re.sub(r'(qcp_p_vls\w+\(&\w+, i0, input_stride, vl\));', lambda mm: mm.group(1) + ' /*@ where b = PI, n = %s, L = IN */;' % NIN, src)


# ---------------------------------------------------------------- store cuts
def row_pure(extra=''):
    ps = [FP, FRAME, '0 <= g', '4 * g < BW', 'block_width == BW - 4 * g', '0 < bh', 'bh <= BH',
          'input == ' + ul('PI + 32 * g'), 'output == ' + ul('PO + 4 * g * OS'),
          'i0 == ' + ul('PI + 32 * g + (BH - bh) * IS'),
          'o0 == ' + ul('PO + 4 * g * OS') + ' + 8 * (BH - bh)',
          'o1 == ' + ul('PO + (4 * g + 1) * OS') + ' + 8 * (BH - bh)',
          'o2 == ' + ul('PO + (4 * g + 2) * OS') + ' + 8 * (BH - bh)',
          'o3 == ' + ul('PO + (4 * g + 3) * OS') + ' + 8 * (BH - bh)',
          'vl == vsl_app(vf, bh)', '1 <= vl', 'vl <= bh', 'vl <= %d' % N]
    return ' && '.join(ps + ([extra] if extra else []))


def cut(pure, sep, exs=()):
    ex = 'exists (g : Z) ' + ' '.join('(%s : list Z)' % e for e in exs) + ', '
    return '/*@ Assert ' + ex + pure + ' && ' + ' * '.join(sep) + ' */\n'


def idx(k):
    return '((4 * g + %d) * OS + 8 * (BH - bh))' % k


def add_cuts(text):
    lines = text.splitlines(keepends=True)
    res = []
    nf = None
    cur = part('4 * g', 'BH - bh')
    regs = {}          # variable -> (nwords, content)
    pend = []          # existential names
    base = '((size_t)i0 - PI)'
    for line in lines:
        mcase = re.search(r'case (\d):', line)
        if mcase:
            nf = int(mcase.group(1))
            cur = part('4 * g', 'BH - bh')
            regs, pend = {}, []
        if nf is not None and 'default:' in line:
            nf = None
        m = re.search(r'qcp_p_vls\w*\(&(\w+), i0, input_stride, vl\)', line)
        if m and nf is not None:
            res.append(line)
            name = m.group(1)
            nfld = nf
            T = 'T%d' % nf
            pend = [T]
            regs[name] = (N * nfld,'rv_ustrided_tupleG(1, 8, %d, %d, vl, %s, IS, IN, %s)' % (nfld, N, base, T))
            continue
        m = re.search(r'qcp_p_vget_\w+\(&(\w+), &(\w+), (\d)\)', line)
        if m and nf is not None:
            res.append(line)
            regs[m.group(1)] = (N,'rv_vget_list(%d, %s, %s)' % (N, m.group(3), regs[m.group(2)][1]))
            continue
        m = re.search(r'qcp_p_vse64_v_u64m1\((o(\d)), &(\w+), vl\)', line)
        if m and nf is not None:
            ok, k, vname = m.group(1), int(m.group(2)), m.group(3)
            I = idx(k)
            sep_regs = ['UInt64Array::full(%s.s, %d, %s)' % (n, w, c) for n, (w, c) in regs.items()]
            T = ['T%d' % nf] if pend else []
            pure_ = row_pure('xt_min(BW - 4 * g, 4) == %d && Zlength(T%d) == %d * (%d - vl) && %s == PO + %s && 0 <= %s && %s + 8 * vl <= %s' %
                             (nf, nf, nf, N, ok, I, I, I, NOUT))
            before = ['UCharArray::full(PI, %s, IN)' % NIN] + sep_regs + [
                'UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur),
                'UCharArray::undef_full(%s, 8 * vl)' % ok,
                'UCharArray::full(PO + %s + 8 * vl, %s - %s - 8 * vl, sublist(%s + 8 * vl, %s, %s))' % (I, NOUT, I, I, NOUT, cur)]
            res.append(cut(pure_, before, T))
            res.append(line)
            cur = 'xt_put(%s, %s, rv_vse_bytes_list(8, vl, %s))' % (cur, I, regs[vname][1])
            pure2 = row_pure('xt_min(BW - 4 * g, 4) == %d && Zlength(T%d) == %d * (%d - vl)' % (nf, nf, nf, N))
            after = ['UCharArray::full(PI, %s, IN)' % NIN] + sep_regs + ['UCharArray::full(PO, %s, %s)' % (NOUT, cur)]
            res.append(cut(pure2, after, T))
            continue
        res.append(line)
    return ''.join(res)


src = add_cuts(src)
sub1('      switch (min(block_width, tile_width)) {',
     '      /*@ Assert exists (g : Z), ' + row_pure('1 <= xt_min(block_width, tile_width) && xt_min(block_width, tile_width) <= 4') + ' && ' + heap(part('4 * g', 'BH - bh')) + ' */\n'
     '      switch (min(block_width, tile_width)) {')
sub1('      i0 = (const uint64_t*) ((uintptr_t) i0 + vl * input_stride);',
     '      /*@ Assert exists (g : Z), ' + row_pure() + ' && ' + heap(part('4 * g', 'BH - bh + vl')) + ' */\n'
     '      i0 = (const uint64_t*) ((uintptr_t) i0 + vl * input_stride);')

body = src
lib = (LIBDIR / ('rvv_contracts_vlen%d.h' % vlen)).read_text()
alias = (LIBDIR / 'rvv_e2_aliases.h').read_text()
shim = r'''
typedef unsigned long long uintptr_t;
#define assert(x) ((void) 0)
#define XNN_UNREACHABLE qcp_assert(0)
#define XNN_UNPREDICTABLE(condition) (!!(condition))
#define XNN_OOB_READS
#define XNN_INLINE inline

/*@ Import Coq Require Import XtLib.XtBaseE */
/*@ Import Coq Require Import XtLib.XtDefs */
/*@ Extern Coq (xt_nin_rows : Z -> Z -> Z -> Z)
               (xt_nout : Z -> Z -> Z -> Z -> Z)
               (xt_strideok : Z -> Z -> Z -> Z -> Z)
               (xt_bytes : list Z -> Z)
               (xt_doz : Z -> Z -> Z)
               (xt_min : Z -> Z -> Z)
               (xt_put : list Z -> Z -> list Z -> list Z)
               (xt_part : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (Zlength : {A} -> list A -> Z) */

XNN_INLINE static size_t doz(size_t a, size_t b)
/*@ Require emp
    Ensure __return == xt_doz(a@pre, b@pre) */
{
  return XNN_UNPREDICTABLE(b < a) ? a - b : 0;
}

XNN_INLINE static size_t min(size_t a, size_t b)
/*@ Require emp
    Ensure __return == xt_min(a@pre, b@pre) */
{
  return XNN_UNPREDICTABLE(b < a) ? b : a;
}

'''
shim = shim.replace('/*@ Import Coq Require Import XtLib.XtDefs */',
                    '/*@ Import Coq Require Import XtLib.XtDefs */\n/*@ Import Coq Require Import XtLibG.XtRvvProfile64_%d */' % vlen)
unit = '#define VEKTO_RVV_USTRIDE\n#define VEKTO_RVV_BYTES_MEM\n' + lib + '\n' + alias + '\n' + shim + body
out.write_text(unit)
print('wrote', out, len(unit))
