#!/usr/bin/env python3
"""Build the annotated AVX2 kernel unit (comments only added) from the rule-tool output.

  avx_unit.py <s8|u8> <normalized.c> <out.c> [--no-where]

The unit = include of the frontend header + the function text of the tool output with annotation comments.
"""
import re
import sys
from pathlib import Path

S = sys.argv[1]
src = Path(sys.argv[2]).read_text()
out = Path(sys.argv[3])
CT = 'char' if S == 's8' else 'unsigned char'
ARR = 'CharArray' if S == 's8' else 'UCharArray'
LO, HI = ('-128', '127') if S == 's8' else ('0', '255')
PI = 'int' if S == 's8' else 'unsigned int'
BO = 'b8s_out' if S == 's8' else 'b8u_out'
K = f'xnn_{S}_vclamp_ukernel__avx2_u128'

body = src[src.index('void xnn_'):]

PURE = ('0 < batch@pre && batch@pre + 15 <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && params == params@pre && '
        f'{LO} <= lo && lo <= {HI} && {LO} <= hi && hi <= {HI}')
PARAMS = f'store(&(params->scalar.min), {PI}, lo) * store(&(params->scalar.max), {PI}, hi)'
VREG = 'UIntArray::full(voutput_min.s, 8, avx_set1_epi8(lo)) * UIntArray::full(voutput_max.s, 8, avx_set1_epi8(hi))'
IN = f'{ARR}::full(input@pre, batch@pre + 15, L)'


def bout(k):
    return f'{BO}(lo, hi, batch@pre, L, {k})'


contract = f'''/*@ With (L : list Z) (lo : Z) (hi : Z)
    Require 0 < batch && batch + 15 <= 9223372036854775807 && input != 0 && output != 0 &&
            {LO} <= lo && lo <= {HI} && {LO} <= hi && hi <= {HI} &&
            {ARR}::full(input, batch + 15, L) * {ARR}::undef_full(output, batch) *
            store(&(params->scalar.min), {PI}, lo) * store(&(params->scalar.max), {PI}, hi)
    Ensure {ARR}::full(input@pre, batch@pre + 15, L) * {ARR}::full(output@pre, batch@pre, {bout("batch@pre")}) *
           store(&(params@pre->scalar.min), {PI}, lo) * store(&(params@pre->scalar.max), {PI}, hi) */'''

inv1 = f'''/*@ Inv Assert exists (q:Z), {PURE} && 0 <= q && 128 * q <= batch@pre && batch == batch@pre - 128 * q &&
      input == input@pre + 128 * q && output == output@pre + 128 * q &&
      {IN} * {ARR}::full(output@pre, 128 * q, {bout("128 * q")}) * {ARR}::undef_full(output, batch) * {PARAMS} * {VREG} */'''
inv2 = f'''/*@ Inv Assert exists (q:Z) (k:Z), {PURE} && 0 <= q && 0 <= k && 128 * q + 32 * k <= batch@pre && batch == batch@pre - 128 * q - 32 * k &&
      batch + 32 * k < 128 && input == input@pre + 128 * q + 32 * k && output == output@pre + 128 * q + 32 * k &&
      {IN} * {ARR}::full(output@pre, 128 * q + 32 * k, {bout("128 * q + 32 * k")}) * {ARR}::undef_full(output, batch) * {PARAMS} * {VREG} */'''
assert0 = f'''/*@ Assert {PURE} && batch == batch@pre && input == input@pre && output == output@pre && batch % sizeof({CT}) == 0 &&
      {IN} * {ARR}::undef_full(output, batch) * {PARAMS} */'''
assert1 = f'''/*@ Assert exists (q:Z), {PURE} && 0 <= q && 128 * q <= batch@pre && batch@pre - 128 * q < 128 &&
      0 <= batch && batch < 16 && 128 * q <= batch@pre - batch &&
      input == input@pre + (batch@pre - batch) && output == output@pre + (batch@pre - batch) &&
      {IN} * {ARR}::full(output@pre, batch@pre - batch, {bout("batch@pre - batch")}) * {ARR}::undef_full(output, batch) * {PARAMS} * {VREG} */'''


def sub(text, old, new, count=1):
    assert text.count(old) >= 1, old
    return text.replace(old, new, count)


body = sub(body, 'XNN_OOB_READS\n{', 'XNN_OOB_READS\n' + contract + '\n{')
body = sub(body, '  assert(batch % sizeof(int8_t) == 0);' if S == 's8' else '  assert(batch % sizeof(uint8_t) == 0);',
           '  ' + assert0 + '\n' + ('  assert(batch % sizeof(int8_t) == 0);' if S == 's8' else '  assert(batch % sizeof(uint8_t) == 0);'))
body = sub(body, '  for (; batch >= 128; batch -= 128) {', '  ' + inv1 + '\n  for (; batch >= 128; batch -= 128) {')
body = sub(body, '  for (; batch >= 32; batch -= 32) {', '  ' + inv2 + '\n  for (; batch >= 32; batch -= 32) {')
body = sub(body, '  if XNN_UNLIKELY(batch != 0) {', '  ' + assert1 + '\n  if XNN_UNLIKELY(batch != 0) {')


def whereload(m):
    return m.group(0)


if '--no-where' not in sys.argv:
    # loads: bind the With-variables of the load contracts (byte offset of the loaded address from input@pre)
    def ld(m):
        fn, v, cast, off = m.group(1), m.group(2), m.group(3), m.group(4)
        k = int(off) if off else 0
        size = 32 if fn == 'mm256' else 16
        return (f'qcpo__{fn}_loadu_si{256 if fn == "mm256" else 128}(&{v}, ({cast}*) input{(" + " + off) if off else ""})'
                f' /*@ where b=input@pre,n=batch@pre+15,i=input-input@pre+{k * size},T=L */;')
    body = re.sub(r'qcpo__(mm256|mm)_loadu_si(?:256|128)\(&(\w+), \((const __m(?:256|128)i)\*\) input(?: \+ (\d+))?\);', ld, body)
    def st(m):
        fn, cast, off = m.group(1), m.group(2), m.group(3)
        size = 32 if fn == 'mm256' else 16
        k = int(off) if off else 0
        return (f'qcpo__{fn}_storeu_si{256 if fn == "mm256" else 128}(({cast}*) output{(" + " + off) if off else ""}, &{m.group(4)})'
                f' /*@ where c=output{(" + " + str(size)) * k} */;')
    body = re.sub(r'qcpo__(mm256|mm)_storeu_si(?:256|128)\(\((__m(?:256|128)i)\*\) output(?: \+ (\d+))?, &(\w+)\);', st, body)
H3, H4 = ('hi', 'lo') if S == 's8' else ('lo', 'hi')
assert2 = f'''/*@ Assert exists (V:list Z), {PURE} && 0 < batch && batch < 16 && (batch & 1) != 0 && input == input@pre + (batch@pre - batch) &&
        output == output@pre + (batch@pre - 1) && avx_byte_{S[0]}(V, 0) == {BO[:-3]}el(lo, hi, batch@pre, L, batch@pre - 1) &&
        {IN} * {ARR}::full(output@pre, batch@pre - 1, {bout("batch@pre - 1")}) * {ARR}::undef_full(output, 1) * {PARAMS} * {VREG} *
        UIntArray::full(vacc.s, 4, V) * UIntArray::full(qcpv_h3.s, 4, avx_cast256_128(avx_set1_epi8({H3}))) * UIntArray::full(qcpv_h4.s, 4, avx_cast256_128(avx_set1_epi8({H4}))) */'''
CAST = 'int8_t' if S == 's8' else 'uint8_t'
body = sub(body, '      *output = (%s)' % CAST, '      ' + assert2 + '\n      *output = (%s)' % CAST)
out.write_text(f'#include "frontend_{S}.h"\n\n' + body)
