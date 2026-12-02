#!/usr/bin/env python3
"""dev: annotated QCP unit of the x86 SSE2 kernel (rule-tool output in X-C form with R58, plus contract and Inv/Assert comments only).
usage: gen.py <outdir>"""
import re
import subprocess
import sys
from pathlib import Path

import os
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rvv_unit as R  # noqa: E402  (shared constants of the RVV unit generator)

LIB = Path(os.environ['VEKTO_LIB'])
LOWERED = Path(os.environ['VEKTO_LOWERED'])
KERNEL = 'xnn_x32_unpool_ukernel__sse2'


def x86(text):
    text = text.replace('UIntArray::full(vfill.s, @L@, rv_vmv_v_x_u32_list(@L@, fill@pre))', 'UIntArray::full(vfill.s, 4, x86_mm_set1_epi32(fill@pre))')
    text = text.replace(' && vsl_ok(@L@, vf)', '').replace(' && vlmax == @L@', '')
    return text


EXTERN = '''/*@ Import Coq Require Import UnpoolSpec.UnpoolSpec */
/*@ Import Coq Require Import UnX86Model.Model */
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
typedef unsigned int uint32_t;
typedef unsigned long long uintptr_t;
/*@ include strategies "ptr_array.strategies" */
/*@ include strategies "uint_array.strategies" */
'''

CONTRACT = '''/*@ With (Off : list Z) (Out : list Z) (X : list Z) (I : list Z) (N : Z) (yb : Z)
    Require 0 < kernel_elements && kernel_elements <= two62 && 0 < channels && channels < two62 &&
            Zlength(Off) == kernel_elements && Zlength(Out) == N && Zlength(X) == channels && Zlength(I) == channels &&
            unpool_win_ok(Off, channels, N) && unpool_idx_ok(I, kernel_elements) &&
            0 <= yb && yb + 4 * N <= two64 &&
            PtrArray::full(output, kernel_elements, unpool_tab(yb, Off)) *
            InUIntArray::full(input, channels, X) *
            IdxUIntArray::full(index, channels, I) *
            UIntArray::full(yb, N, Out)
    Ensure PtrArray::full(output@pre, kernel_elements@pre, unpool_tab(yb, Off)) *
           InUIntArray::full(input@pre, channels@pre, X) *
           IdxUIntArray::full(index@pre, channels@pre, I) *
           UIntArray::full(yb, N, unpool_ref(Off, X, I, fill@pre, channels@pre, Out)) */'''

GLOB = x86(R.GLOB)
CONST = x86(R.CONST)
A = R.A
PRE = R.PRE
FILLED = R.FILLED
K = R.K
TAB = R.TAB
PTS = R.PTS

PURE_W = ('j == kernel_elements@pre - kernel_elements && 0 <= j && j < kernel_elements@pre && os == output@pre + (j + 1) && '
          'channels == channels@pre && input == input@pre && index == index@pre && ' + GLOB)

# window carve with `dd` cells already written (dd is an expression): prefix, written part, undef rest (o, cc), suffix
def carved(dd, cc):
    return ('UIntArray::full(yb, ' + A + ', sublist(0, ' + A + ', ' + FILLED + ')) * '
            'UIntArray::full(' + PRE + ', ' + dd + ', rep(fill@pre, ' + dd + ')) * '
            'UIntArray::undef_full(o, ' + cc + ') * '
            'UIntArray::full(pointer_offset(yb, ' + A + ' + channels@pre, unsigned int), N - ' + A + ' - channels@pre, '
            'sublist(' + A + ' + channels@pre, N, ' + FILLED + '))')


# outer loop (R58 form): invariant at the head, j windows done
INV_OUT = ('/*@ Inv exists j, 0 <= j && j < kernel_elements@pre && j == kernel_elements@pre - kernel_elements && os == output@pre + j && '
           'channels == channels@pre && input == input@pre && index == index@pre && ' + GLOB + ' &&\n'
           '      UIntArray::full(yb, N, ' + FILLED + ') * ' + PTS('j') + ' * ' + CONST + ' */\n  ')

ASSERT_ENTRY = ('/*@ Assert exists j, ' + PURE_W + ' && o == yb + 4 * ' + A + ' && c == channels@pre &&\n'
                '      ' + carved('0', 'c') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')

# the for loop: dd = channels@pre - c cells written, a multiple of 4
INV_FOR = ('/*@ Inv exists j d, ' + PURE_W + ' && 0 <= d && d <= channels@pre && d == channels@pre - c && d % 4 == 0 && '
           'o == yb + 4 * (' + A + ' + d) &&\n      ' + carved('d', 'c') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')
# at the end of the for body (before c -= 4 and o already advanced): the same state with c replaced by c - 4
ASSERT_FOR_END = ('/*@ Assert exists j d, ' + PURE_W + ' && 4 <= c && 0 <= d && d + 4 <= channels@pre && d == channels@pre - c && d % 4 == 0 && '
                  'o == yb + 4 * (' + A + ' + d + 4) &&\n      ' + carved('d + 4', 'c - 4') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n      ')

# after the for loop and after the 2-cell and 1-cell tail steps: e2 = c & 2 cells written in the tail so far
def tail_state(e):
    return ('0 <= j && j < kernel_elements@pre && ' +
            carved('(channels@pre - c) + ' + e, 'c - ' + e))

ASSERT_AFTER2 = ('/*@ Assert exists j, ' + PURE_W + ' && c < 4 && 0 <= c && (channels@pre - c) % 4 == 0 && c != 0 && '
                 'o == yb + 4 * (' + A + ' + (channels@pre - c) + (c & 2)) &&\n      ' +
                 carved('(channels@pre - c) + (c & 2)', 'c - (c & 2)') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n      ')

# inside `if (c & 1)`: exactly one cell is left; it becomes a store permission (a write needs a store, not an undef array)
ASSERT_ONE = ('/*@ Assert exists j, ' + PURE_W + ' && c < 4 && 0 < c && (channels@pre - c) % 4 == 0 && c - (c & 2) == 1 && '
              'o == yb + 4 * (' + A + ' + (channels@pre - c) + (c & 2)) &&\n      ' +
              carved('(channels@pre - c) + (c & 2)', 'c - (c & 2)').replace('UIntArray::undef_full(o, c - (c & 2))', 'undef_data_at((int*) o)') +
              ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n        ')

# end of the window body: everything written (before kernel_elements is decremented: j is still the window index)
ASSERT_WIN_END = ('/*@ Assert exists j, ' + PURE_W + ' && c < 4 && o == yb + 4 * (' + A + ' + channels@pre - (c & 1)) &&\n      '
                  'UIntArray::full(yb, N, fills(Out, sublist(0, j + 1, Off), channels@pre, fill@pre)) * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')

# back edge of the outer loop (after the decrement): the head invariant, with the block locals o and c mentioned
ASSERT_BACK = INV_OUT.replace('/*@ Inv ', '/*@ Assert ').replace('exists j, ', 'exists j, c < 4 && o == yb + 4 * (Znth(@J@ - 1, Off, 0) + channels@pre - (c & 1)) && ')

INV_SCAT_END = x86(R.INV_SCAT)                      # state after one more step: 0 < t <= channels@pre
INV_SCAT = INV_SCAT_END.replace('0 < t && t <= channels@pre', '0 <= t && t < channels@pre')   # loop head: t steps done, channels left > 0
ASSERT_SCAT = x86(R.ASSERT_SCAT)


def read(p):
    return Path(p).read_text()


def expand_header(out, flags):
    cmd = ['gcc', '-E', '-P', '-CC', '-nostdinc'] + ['-D' + f for f in flags] + [str(LIB / 'x86/x86_contracts.h')]
    (out / 'x86_contracts.h').write_text(subprocess.run(cmd, check=True, capture_output=True, text=True).stdout)


def build(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    expand_header(out, ['VEKTO_X86_BYTES_CHAR', 'VEKTO_X86_STORE_WORDS'])
    low = read(LOWERED / 'x86/x32-unpool-sse2.normalized.c')
    fn = low[low.index('void ' + KERNEL + '('):]
    brace = fn.index('{')
    sig, body = fn[:brace].rstrip(), fn[brace:]

    def sub(text, old, new):
        assert text.count(old) == 1, old
        return text.replace(old, new)

    body = sub(body, '  uint32_t** os = output;\n  while (1) {\n', '  uint32_t** os = output;\n  ' + INV_OUT + 'while (1) {\n')
    body = sub(body, '    size_t c = channels;\n', '    size_t c = channels;\n    ' + ASSERT_ENTRY)
    body = sub(body, '    for (; c >= 4; c -= 4) {\n', '    ' + INV_FOR + 'for (; c >= 4; c -= 4) {\n')
    body = sub(body, '      o += 4;\n    }\n', '      o += 4;\n      ' + ASSERT_FOR_END + '}\n')
    body = sub(body, '      if (c & 1) {\n', '      ' + ASSERT_AFTER2 + 'if (c & 1) {\n        ' + ASSERT_ONE)
    body = sub(body, '    kernel_elements -= 1;  /* R15: moved from the do-while condition */\n    if (!(kernel_elements != 0)) break;  /* R58: moved from the do-while condition */\n  }\n',
               '    ' + ASSERT_WIN_END + 'kernel_elements -= 1;  /* R15: moved from the do-while condition */\n    if (!(kernel_elements != 0)) break;  /* R58: moved from the do-while condition */\n    ' + ASSERT_BACK + '}\n')
    body = sub(body, '  size_t offset = 0;\n  while (1) {\n', '  size_t offset = 0;\n  ' + INV_SCAT.replace('/*@ Inv ', '/*@ Assert ') + INV_SCAT + 'while (1) {\n')
    body = sub(body, '    const uint32_t i = *index; index += 1;\n', '    ' + ASSERT_SCAT + 'const uint32_t i = *index; index += 1;\n')
    body = sub(body, '    if (!(channels != 0)) break;  /* R58: moved from the do-while condition */\n  }\n',
               '    ' + INV_SCAT_END.replace('/*@ Inv ', '/*@ Assert i == Znth(channels@pre - channels - 1, I, 0) && ') +
               'if (!(channels != 0)) break;  /* R58: moved from the do-while condition */\n  }\n')
    text = '#include "x86_contracts.h"\n' + EXTERN + '\n' + sig + '\n' + CONTRACT + '\n' + R.fin(body) + '\n'
    (out / 'kernel.c').write_text(text)


if __name__ == '__main__':
    build(sys.argv[1])
