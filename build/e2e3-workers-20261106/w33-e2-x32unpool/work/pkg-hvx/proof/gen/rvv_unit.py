#!/usr/bin/env python3
"""dev: annotated QCP unit of the RVV kernel (rule-tool output + contract + Inv/Assert comments only).
usage: gen.py <vlen> <outdir>"""
import os
import re
import sys
from pathlib import Path

LIB = Path(os.environ['VEKTO_LIB'])          # package copy of the unified contract library (contracts/lib)
LOWERED = Path(os.environ['VEKTO_LOWERED'])  # rule-tool output of the run (proof/lowered regenerated)
KERNEL = 'xnn_x32_unpool_ukernel__rvv'
VLMAX = {128: 32, 256: 64, 512: 128}

EXTERN = '''/*@ Import Coq Require Import UnpoolSpec.UnpoolSpec */
/*@ Import Coq Require Import UnRvvModel@V@.Model */
/*@ Extern Coq (InUIntArray::full : Z -> Z -> list Z -> Assertion)
               (IdxUIntArray::full : Z -> Z -> list Z -> Assertion)
               (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (PtrArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (InUIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (IdxUIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (unpool_tab : Z -> list Z -> list Z)
               (unpool_win_ok : list Z -> Z -> Z -> Prop)
               (unpool_idx_ok : list Z -> Z -> Prop)
               (rep : Z -> Z -> list Z)
               (fills : list Z -> list Z -> Z -> Z -> list Z)
               (scat : list Z -> list Z -> list Z -> list Z -> Z -> list Z)
               (unpool_ref : list Z -> list Z -> list Z -> Z -> Z -> list Z -> list Z)
               (two64 : Z) (two62 : Z) */
typedef unsigned long long uintptr_t;
/*@ include strategies "ptr_array.strategies" */
/*@ include strategies "uint_array.strategies" */
'''

CONTRACT = '''/*@ With (vf : Z -> Z) (Off : list Z) (Out : list Z) (X : list Z) (I : list Z) (N : Z) (yb : Z)
    Require 0 < kernel_elements && kernel_elements <= two62 && 0 < channels && channels < two62 &&
            Zlength(Off) == kernel_elements && Zlength(Out) == N && Zlength(X) == channels && Zlength(I) == channels &&
            unpool_win_ok(Off, channels, N) && unpool_idx_ok(I, kernel_elements) && vsl_ok(@L@, vf) &&
            0 <= yb && yb + 4 * N <= two64 &&
            PtrArray::full(output, kernel_elements, unpool_tab(yb, Off)) *
            InUIntArray::full(input, channels, X) *
            IdxUIntArray::full(index, channels, I) *
            UIntArray::full(yb, N, Out)
    Ensure PtrArray::full(output@pre, kernel_elements@pre, unpool_tab(yb, Off)) *
           InUIntArray::full(input@pre, channels@pre, X) *
           IdxUIntArray::full(index@pre, channels@pre, I) *
           UIntArray::full(yb, N, unpool_ref(Off, X, I, fill@pre, channels@pre, Out)) */'''

# facts that hold everywhere in the kernel (parameters are never reassigned except kernel_elements, channels, index, input)
GLOB = ('0 < kernel_elements@pre && kernel_elements@pre <= two62 && 0 < channels@pre && channels@pre < two62 && '
        'Zlength(Off) == kernel_elements@pre && Zlength(Out) == N && Zlength(X) == channels@pre && Zlength(I) == channels@pre && '
        'unpool_win_ok(Off, channels@pre, N) && unpool_idx_ok(I, kernel_elements@pre) && vsl_ok(@L@, vf) && '
        '0 <= yb && yb + 4 * N <= two64 && output == output@pre && fill == fill@pre && vlmax == @L@')
TAB = 'unpool_tab(yb, Off)'
K = 'kernel_elements@pre'


def PTS(J):
    return ('PtrArray::full(output@pre, ' + J + ', sublist(0, ' + J + ', ' + TAB + ')) * '
            'PtrArray::full(os, ' + K + ' - (' + J + '), sublist(' + J + ', ' + K + ', ' + TAB + '))')


CONST = ('InUIntArray::full(input@pre, channels@pre, X) * IdxUIntArray::full(index@pre, channels@pre, I) * '
         'UIntArray::full(vfill.s, @L@, rv_vmv_v_x_u32_list(@L@, fill@pre))')
FILLED = 'fills(Out, sublist(0, j, Off), channels@pre, fill@pre)'
A = 'Znth(j, Off, 0)'
PRE = 'pointer_offset(yb, ' + A + ', unsigned int)'

INV_OUTER = ('/*@ Inv exists j, 0 < j && j <= kernel_elements@pre && kernel_elements == kernel_elements@pre - j && '
             'os == output@pre + j && channels == channels@pre && input == input@pre && index == index@pre && ' + GLOB + ' &&\n'
             '      UIntArray::full(yb, N, ' + FILLED + ') * ' + PTS('j') + ' * ' + CONST + ' */\n  ')

CARVED = ('UIntArray::full(yb, ' + A + ', sublist(0, ' + A + ', ' + FILLED + ')) * '
          'UIntArray::full(' + PRE + ', @D@, rep(fill@pre, @D@)) * '
          'UIntArray::undef_full(o, c) * '
          'UIntArray::full(pointer_offset(yb, ' + A + ' + channels@pre, unsigned int), N - ' + A + ' - channels@pre, '
          'sublist(' + A + ' + channels@pre, N, ' + FILLED + '))')

ASSERT_ENTRY = ('/*@ Assert exists j, 0 <= j && j < kernel_elements@pre && kernel_elements == kernel_elements@pre - j && '
                'os == output@pre + (j + 1) && o == yb + 4 * ' + A + ' && c == channels@pre && channels == channels@pre && '
                'input == input@pre && index == index@pre && ' + GLOB + ' &&\n'
                '      ' + CARVED.replace('@D@', '0') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')

INV_INNER = ('/*@ Inv exists j d, 0 <= j && j < kernel_elements@pre && kernel_elements == kernel_elements@pre - j && '
             'os == output@pre + (j + 1) && 0 < d && d <= channels@pre && c == channels@pre - d && '
             'o == yb + 4 * (' + A + ' + d) && channels == channels@pre && input == input@pre && index == index@pre && ' + GLOB + ' &&\n'
             '      ' + CARVED.replace('@D@', 'd') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')

ASSERT_EXIT = ('/*@ Assert exists j, 0 <= j && j < kernel_elements@pre && kernel_elements == kernel_elements@pre - j && '
               'os == output@pre + (j + 1) && c == 0 && o == yb + 4 * (' + A + ' + channels@pre) && channels == channels@pre && '
               'input == input@pre && index == index@pre && ' + GLOB + ' &&\n'
               '      UIntArray::full(yb, N, fills(Out, sublist(0, j + 1, Off), channels@pre, fill@pre)) * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')

SCAT = 'scat(Off, X, I, fills(Out, Off, channels@pre, fill@pre), t)'
INV_SCAT = ('/*@ Inv exists t, 0 < t && t <= channels@pre && channels == channels@pre - t && offset == 4 * t && '
            'input == input@pre + t && index == index@pre + t && kernel_elements == 0 && os == output@pre + kernel_elements@pre && ' + GLOB + ' &&\n'
            '      UIntArray::full(yb, N, ' + SCAT + ') * PtrArray::full(output@pre, ' + K + ', ' + TAB + ') * ' + CONST + ' */\n  ')

IX = 'Znth(Znth(t, I, 0), Off, 0) + t'
SCT = 'scat(Off, X, I, fills(Out, Off, channels@pre, fill@pre), t)'
ASSERT_SCAT = ('/*@ Assert exists t, 0 <= t && t < channels@pre && channels == channels@pre - t && offset == 4 * t && '
               'input == input@pre + t && index == index@pre + t && kernel_elements == 0 && os == output@pre + kernel_elements@pre && ' + GLOB + ' &&\n'
               '      0 <= Znth(t, I, 0) && Znth(t, I, 0) < kernel_elements@pre && 0 <= ' + TAB + '[Znth(t, I, 0)] && ' + TAB + '[Znth(t, I, 0)] + offset < 65536 * 65536 * 65536 * 65536 &&' + TAB + '[Znth(t, I, 0)] == yb + 4 * Znth(Znth(t, I, 0), Off, 0) && 0 <= ' + IX + ' && ' + IX + ' < N &&\n'
               '      store(index, unsigned int, Znth(t, I, 0)) * IdxUIntArray::missing_i(index@pre, t, 0, channels@pre, I) *\n'
               '      store(input, unsigned int, Znth(t, X, 0)) * InUIntArray::missing_i(input@pre, t, 0, channels@pre, X) *\n'
               '      store(' + TAB + '[Znth(t, I, 0)] + offset, unsigned int, Znth(' + IX + ', ' + SCT + ', 0)) * '
               'UIntArray::missing_i(yb, ' + IX + ', 0, N, ' + SCT + ') *\n'
               '      PtrArray::full(output@pre, ' + K + ', ' + TAB + ') * UIntArray::full(vfill.s, @L@, rv_vmv_v_x_u32_list(@L@, fill@pre)) */\n    ')

ASSERT_SPLIT = ('/*@ Assert exists j d, 0 <= j && j < kernel_elements@pre && kernel_elements == kernel_elements@pre - j && '
                'os == output@pre + (j + 1) && 0 <= d && d < channels@pre && c == channels@pre - d && '
                'o == yb + 4 * (' + A + ' + d) && 1 <= n && n <= c && n == vsl_app(vf, c) && channels == channels@pre && input == input@pre && index == index@pre && ' + GLOB + ' &&\n'
                '      UIntArray::full(yb, ' + A + ', sublist(0, ' + A + ', ' + FILLED + ')) * '
                'UIntArray::full(' + PRE + ', d, rep(fill@pre, d)) * '
                'UIntArray::undef_full(o, n) * '
                'UIntArray::undef_full(pointer_offset(o, n, unsigned int), c - n) * '
                'UIntArray::full(pointer_offset(yb, ' + A + ' + channels@pre, unsigned int), N - ' + A + ' - channels@pre, '
                'sublist(' + A + ' + channels@pre, N, ' + FILLED + ')) * ' + PTS('j + 1') + ' * ' + CONST + ' */\n      ')


def fin(text):
    # ghost indices j (windows done), d (cells done in the window), t (scatter steps) are defined by equalities with the ghost on
    # the left (the shape QCP's partial solver can instantiate)
    text = text.replace('@J@', 'j')
    text = text.replace('kernel_elements == kernel_elements@pre - j', 'j == kernel_elements@pre - kernel_elements')
    text = text.replace('c == channels@pre - d', 'd == channels@pre - c')
    text = text.replace('channels == channels@pre - t', 't == channels@pre - channels')
    return text


def read(p):
    return Path(p).read_text()


def build(vlen, out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    L = str(VLMAX[vlen])
    header = read(LIB / 'rvv' / ('rvv_contracts_vlen%d.h' % vlen))
    (out / 'rvv_contracts.h').write_text(header)
    low = read(LOWERED / 'rvv/x32-unpool-rvv.lowered.c')
    fn = low[low.index('void ' + KERNEL + '('):]
    brace = fn.index('{')
    sig, body = fn[:brace].rstrip(), fn[brace:]

    def sub(text, old, new):
        assert body_count(text, old) == 1, old
        return text.replace(old, new)

    def body_count(text, old):
        return text.count(old)

    # anchors
    body = sub(body, '    size_t c = channels;\n', '    size_t c = channels;\n    ' + ASSERT_ENTRY)
    body = sub(body, '      const size_t n = __riscv_vsetvl_e32m8(c);\n', '      const size_t n = __riscv_vsetvl_e32m8(c) /*@ where vf = vf */;\n      ' + ASSERT_SPLIT)
    body = sub(body, '    } while (c != 0);\n', '      ' + INV_INNER.replace('/*@ Inv ', '/*@ Assert 1 <= n && n <= channels@pre && ') + '}\n    ' + INV_INNER + 'while (c != 0);\n    ' + ASSERT_EXIT)
    body = sub(body, '  } while (kernel_elements != 0);\n', '  ' + INV_OUTER.replace('/*@ Inv ', '/*@ Assert ').replace('exists j, ', 'exists j, c == 0 && o == yb + 4 * (Znth(@J@ - 1, Off, 0) + channels@pre) && ') + '}\n  ' + INV_OUTER + 'while (kernel_elements != 0);\n')
    body = sub(body, '    const uint32_t i = *index; index += 1;\n', '    ' + ASSERT_SCAT + 'const uint32_t i = *index; index += 1;\n')
    body = sub(body, '  } while (channels != 0);\n', '  ' + INV_SCAT.replace('/*@ Inv ', '/*@ Assert i == Znth(channels@pre - channels - 1, I, 0) && ') + '}\n  ' + INV_SCAT + 'while (channels != 0);\n')
    body = fin(body)
    text = '#include "rvv_contracts.h"\n' + EXTERN.replace('@V@', str(vlen)) + '\n' + sig + '\n' + CONTRACT + '\n' + body + '\n'
    text = text.replace('@L@', L)
    (out / 'kernel.c').write_text(text)


if __name__ == '__main__':
    build(int(sys.argv[1]), sys.argv[2])
