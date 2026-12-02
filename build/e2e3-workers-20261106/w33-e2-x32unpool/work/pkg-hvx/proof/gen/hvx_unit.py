#!/usr/bin/env python3
"""dev: annotated QCP unit of the HVX kernel (rule-tool output in X-C form with R58, plus contract and Inv/Assert comments only).
usage: gen.py <outdir>   (reuses the pieces of the x86 generator; the vector register is `vfill.s` = 128 bytes = hvx_vsplat)"""
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
W = HERE.parents[1]
import importlib.util  # noqa: E402
sys.path.insert(0, str(HERE))
_spec = importlib.util.spec_from_file_location('xgen', str(HERE / 'x86_unit.py'))
XG = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(XG)

LIB = Path(os.environ['VEKTO_LIB'])
KERNEL = 'xnn_x32_unpool_ukernel__hvx'
R = XG.R
X86_CONST = 'UIntArray::full(vfill.s, 4, x86_mm_set1_epi32(fill@pre))'
HVX_CONST = 'UCharArray::full(vfill.s, 128, hvx_vsplat(fill@pre))'


def hv(text):
    assert X86_CONST in text or text.count('vfill') == 0, text[:80]
    return text.replace(X86_CONST, HVX_CONST)


EXTERN = XG.EXTERN.replace('typedef unsigned int uint32_t;\n', '').replace('/*@ Import Coq Require Import UnX86Model.Model */\n', '')
CONTRACT = XG.CONTRACT
A, PRE, FILLED, PTS, CONST, PURE_W, carved = XG.A, XG.PRE, XG.FILLED, XG.PTS, hv(XG.CONST), hv(XG.PURE_W), XG.carved

INV_OUT = hv(XG.INV_OUT)
ASSERT_ENTRY = hv(XG.ASSERT_ENTRY)
INV_FOR = hv(XG.INV_FOR).replace('d % 4 == 0', 'd % 32 == 0')
ASSERT_FOR_END = ('/*@ Assert exists j d, ' + PURE_W + ' && 32 <= c && 0 <= d && d + 32 <= channels@pre && d == channels@pre - c && d % 32 == 0 && '
                  'o == yb + 4 * (' + A + ' + d + 32) &&\n      ' + carved('d + 32', 'c - 32') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n      ')
# after the for loop: c < 32 cells are left
ASSERT_AFTER_FOR = ('/*@ Assert exists j d, ' + PURE_W + ' && c < 32 && 0 <= c && 0 <= d && d <= channels@pre && d == channels@pre - c && d % 32 == 0 && '
                    'o == yb + 4 * (' + A + ' + d) &&\n      ' + carved('d', 'c') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')
# before the vstu: 1 <= c < 32
ASSERT_TAIL = ('/*@ Assert exists j d, ' + PURE_W + ' && 0 < c && c < 32 && 0 <= d && d <= channels@pre && d == channels@pre - c && d % 32 == 0 && '
               'o == yb + 4 * (' + A + ' + d) &&\n      ' + carved('d', 'c') + ' * ' + PTS('j + 1') + ' * ' + CONST + ' */\n      ')
# the window is complete (both paths): o is the start of the part written last
ASSERT_WIN_END = ('/*@ Assert exists j, ' + PURE_W + ' && c < 32 && o == yb + 4 * (' + A + ' + channels@pre - c) &&\n      '
                  'UIntArray::full(yb, N, fills(Out, sublist(0, j + 1, Off), channels@pre, fill@pre)) * ' + PTS('j + 1') + ' * ' + CONST + ' */\n    ')
ASSERT_BACK = INV_OUT.replace('/*@ Inv ', '/*@ Assert ').replace('exists j, ', 'exists j, c < 32 && o == yb + 4 * (Znth(@J@ - 1, Off, 0) + channels@pre - c) && ')
INV_SCAT_END = hv(XG.INV_SCAT_END)
INV_SCAT = hv(XG.INV_SCAT)
ASSERT_SCAT = hv(XG.ASSERT_SCAT)


def read(p):
    return Path(p).read_text()


def build(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    cmd = ['gcc', '-E', '-P', '-CC', '-nostdinc', '-DVEKTO_HVX_VSTU_WORDS', str(LIB / 'hvx/hvx_contracts.h')]
    (out / 'hvx_contracts.h').write_text(subprocess.run(cmd, check=True, capture_output=True, text=True).stdout)
    low = read(os.environ['VEKTO_LOWERED'] + '/hvx/x32-unpool-hvx.lowered.c')
    fn = low[low.index('void ' + KERNEL + '('):]
    brace = fn.index('{')
    sig, body = fn[:brace].rstrip(), fn[brace:]

    def sub(text, old, new):
        assert text.count(old) == 1, old
        return text.replace(old, new)

    body = sub(body, '  uint32_t** os = output;\n  while (1) {\n', '  uint32_t** os = output;\n  ' + INV_OUT + 'while (1) {\n')
    body = sub(body, '    size_t c = channels;\n', '    size_t c = channels;\n    ' + ASSERT_ENTRY)
    body = sub(body, '    for (; c >= 32; c -= 32) {\n', '    ' + INV_FOR + 'for (; c >= 32; c -= 32) {\n')
    body = sub(body, '      o += 32;\n    }\n', '      o += 32;\n      ' + ASSERT_FOR_END + '}\n    ' + ASSERT_AFTER_FOR)
    body = sub(body, '    if (c != 0) {\n', '    if (c != 0) {\n      ' + ASSERT_TAIL)
    body = sub(body, '    kernel_elements -= 1;  /* R15: moved from the do-while condition */\n    if (!(kernel_elements != 0)) break;  /* R58: moved from the do-while condition */\n  }\n',
               '    ' + ASSERT_WIN_END + 'kernel_elements -= 1;  /* R15: moved from the do-while condition */\n    if (!(kernel_elements != 0)) break;  /* R58: moved from the do-while condition */\n    ' + ASSERT_BACK + '}\n')
    body = sub(body, '  size_t offset = 0;\n  while (1) {\n', '  size_t offset = 0;\n  ' + INV_SCAT.replace('/*@ Inv ', '/*@ Assert ') + INV_SCAT + 'while (1) {\n')
    body = sub(body, '    const uint32_t i = *index; index += 1;\n', '    ' + ASSERT_SCAT + 'const uint32_t i = *index; index += 1;\n')
    body = sub(body, '    if (!(channels != 0)) break;  /* R58: moved from the do-while condition */\n  }\n',
               '    ' + INV_SCAT_END.replace('/*@ Inv ', '/*@ Assert i == Znth(channels@pre - channels - 1, I, 0) && ') +
               'if (!(channels != 0)) break;  /* R58: moved from the do-while condition */\n  }\n')
    text = '#include "hvx_contracts.h"\n' + EXTERN + '\n' + sig + '\n' + CONTRACT + '\n' + R.fin(body) + '\n'
    (out / 'kernel.c').write_text(text)


if __name__ == '__main__':
    build(sys.argv[1])
