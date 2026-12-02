#!/usr/bin/env python3
"""Annotate the lowered x24 RVV target (only comments are added) and assemble the QCP unit.
usage: gen_unit.py <vlen> <out.c>
E = 3 (3-byte elements), one column per outer pass (strided segment load of 3 byte planes + interleaving segment store), N = vlen / 8 lanes."""
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBDIR = Path(os.environ.get('XT_LIB', '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.3')) / 'rvv'
vlen = int(sys.argv[1])
out = Path(sys.argv[2])
N = vlen // 8

src = (HERE / 'lowered/x24-transposec-vl-rvv.lowered.c').read_text()
src = src[src.index('void xnn_x24_transposec_ukernel__vlx1_rvv('):]


def ul(x):
    return 'unsigned_last_nbits(%s, 64)' % x


NIN = 'xt_nin_rows(BH, IS, 3 * BW)'
NOUT = 'xt_nout(3, BW, BH, OS)'
W64 = '18446744073709551615'
FP = ('1 <= BW && 1 <= BH && xt_strideok_all(3, BH, BW, IS) == 1 && xt_strideok_all(3, BW, BH, OS) == 1 && 0 <= IS && IS <= %s && 0 <= OS && OS <= %s && '
      '0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s && Zlength(IN) == %s && Zlength(OLD) == %s && xt_bytes(IN) == 1 && vsl_ok(%d, vf)'
      % (W64, W64, NIN, W64, NIN, NOUT, W64, NIN, NOUT, N))
FRAME = 'input_stride == IS && output_stride == OS && block_height == BH'


def heap(part):
    return 'UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, %s)' % (NIN, NOUT, part)


def part(jm, ir):
    return 'xt_part(3, 1, IN, OLD, BW, BH, IS, OS, %s, %s)' % (jm, ir)


def outer_inv():
    return ('exists G, ' + ' && '.join([FP, FRAME, '1 <= G', 'G <= BW', 'block_width == BW - G', 'input == ' + ul('PI + 3 * G'), 'output == ' + ul('PO + G * OS')])
            + ' && ' + heap(part('G', '0')))


def row_inv():
    return ('exists g, ' + ' && '.join([FP, FRAME, '0 <= g', 'g < BW', 'block_width == BW - g', '0 <= bh', 'bh <= BH',
                                        'input == ' + ul('PI + 3 * g'), 'output == ' + ul('PO + g * OS'),
                                        'i0 == ' + ul('PI + 3 * g + (BH - bh) * IS'),
                                        'o0 == ' + ul('PO + g * OS') + ' + 3 * (BH - bh)']) + ' && ' + heap(part('g', 'BH - bh')))


contract = ('\n/*@ With (IN : list Z) (OLD : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z) (vf : Z -> Z)\n'
            '    Require input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH &&\n'
            '            1 <= BW && 1 <= BH && xt_strideok_all(3, BH, BW, IS) == 1 && xt_strideok_all(3, BW, BH, OS) == 1 && vsl_ok(%d, vf) &&\n'
            '            0 <= PI && PI + %s <= %s && %s <= 9223372036854775807 && 0 <= PO && PO + %s <= %s &&\n'
            '            UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, OLD)\n'
            '    Ensure UCharArray::full(PI, %s, IN) * UCharArray::full(PO, %s, xt_result(3, IN, OLD, BW, BH, IS, OS)) */\n'
            % (N, NIN, W64, NIN, NOUT, W64, NIN, NOUT, NIN, NOUT))
m = re.search(r'(void xnn_x24_transposec_ukernel__vlx1_rvv\([^)]*\))\s*XNN_OOB_READS\s*\{', src)
src = src[:m.end(1)] + ' XNN_OOB_READS' + contract + '{' + src[m.end():]


def sub1(old, new):
    global src
    assert src.count(old) == 1, old
    src = src.replace(old, new)


entry0 = ('input == PI && output == PO && input_stride == IS && output_stride == OS && block_width == BW && block_height == BH && ' + FP + ' && ' + heap('OLD'))
sub1('  assert(output_stride >= block_height * 3);', '  /*@ Assert ' + entry0 + ' */\n  assert(output_stride >= block_height * 3);')
sub1('    block_width -= 1;\n  } while (block_width != 0);', '    block_width -= 1;\n  }\n  /*@ Inv ' + outer_inv() + ' */\n  while (block_width != 0);')
sub1('    while (bh != 0) {', '    /*@ Inv ' + row_inv() + ' */\n    while (bh != 0) {')
sub1('__riscv_vsetvl_e8m1(bh);', '__riscv_vsetvl_e8m1(bh) /*@ where vf = vf */;')
sub1('qcp_p_vlsseg3e8_v_u8m1x3(&tuple, i0, input_stride, vl);', 'qcp_p_vlsseg3e8_v_u8m1x3(&tuple, i0, input_stride, vl) /*@ where b = PI, n = %s, L = IN */;' % NIN)


def row_pure(extra=''):
    ps = [FP, FRAME, '0 <= g', 'g < BW', 'block_width == BW - g', '0 < bh', 'bh <= BH',
          'input == ' + ul('PI + 3 * g'), 'output == ' + ul('PO + g * OS'),
          'i0 == ' + ul('PI + 3 * g + (BH - bh) * IS'),
          'o0 == ' + ul('PO + g * OS') + ' + 3 * (BH - bh)',
          'vl == vsl_app(vf, bh)', '1 <= vl', 'vl <= bh', 'vl <= %d' % N]
    return ' && '.join(ps + ([extra] if extra else []))


I = '(g * OS + 3 * (BH - bh))'
TUP = 'rv_ustrided_tupleG(1, 1, 3, %d, vl, ((size_t)i0 - PI), IS, IN, T)' % N
REG = 'UCharArray::full(tuple.s, %d, %s)' % (3 * N, TUP)
cur = part('g', 'BH - bh')
before_pure = row_pure('Zlength(T) == 3 * (%d - vl) && o0 == PO + %s && 0 <= %s && %s + 3 * vl <= %s' % (N, I, I, I, NOUT))
before = ['UCharArray::full(PI, %s, IN)' % NIN, REG, 'UCharArray::full(PO, %s, sublist(0, %s, %s))' % (I, I, cur), 'UCharArray::undef_full(o0, 3 * vl)',
          'UCharArray::full(PO + %s + 3 * vl, %s - %s - 3 * vl, sublist(%s + 3 * vl, %s, %s))' % (I, NOUT, I, I, NOUT, cur)]
newcur = 'xt_put(%s, %s, rv_vsseg_list(3, %d, vl, %s))' % (cur, I, N, TUP)
after_pure = row_pure('Zlength(T) == 3 * (%d - vl)' % N)
after = ['UCharArray::full(PI, %s, IN)' % NIN, REG, 'UCharArray::full(PO, %s, %s)' % (NOUT, newcur)]
sub1('      qcp_p_vsseg3e8_v_u8m1x3(o0, &tuple, vl);',
     '      /*@ Assert exists (g : Z) (T : list Z), ' + before_pure + ' && ' + ' * '.join(before) + ' */\n'
     '      qcp_p_vsseg3e8_v_u8m1x3(o0, &tuple, vl);\n'
     '      /*@ Assert exists (g : Z) (T : list Z), ' + after_pure + ' && ' + ' * '.join(after) + ' */')
sub1('      i0 = (const uint8_t*) ((uintptr_t) i0 + vl * input_stride);',
     '      /*@ Assert exists (g : Z) (T : list Z), ' + row_pure('Zlength(T) == 3 * (%d - vl)' % N) + ' && UCharArray::full(PI, %s, IN) * %s * UCharArray::full(PO, %s, %s) */\n' % (NIN, REG, NOUT, part('g', 'BH - bh + vl')) +
     '      i0 = (const uint8_t*) ((uintptr_t) i0 + vl * input_stride);')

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
/*@ Import Coq Require Import XtLibG.XtRvvProfile8_%d */
/*@ Extern Coq (xt_nin_rows : Z -> Z -> Z -> Z)
               (xt_nout : Z -> Z -> Z -> Z -> Z)
               (xt_strideok_all : Z -> Z -> Z -> Z -> Z)
               (xt_bytes : list Z -> Z)
               (xt_put : list Z -> Z -> list Z -> list Z)
               (xt_part : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (xt_result : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (Zlength : {A} -> list A -> Z) */

''' % vlen
unit = '#define VEKTO_RVV_USTRIDE\n' + lib + '\n' + alias + '\n' + shim + body
out.write_text(unit)
print('wrote', out, len(unit))
