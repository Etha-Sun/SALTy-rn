#!/usr/bin/env python3
"""Build the annotated NEON kernel unit (comments only added) from the rule-tool output.

  neon_unit.py <s8|u8> <lowered.c> <out.c> [--stop-after N]

The unit = include of the model/frontend headers + the function text of the tool output with annotation comments.
"""
import re
import sys
from pathlib import Path

S = sys.argv[1]
src = Path(sys.argv[2]).read_text()
out = Path(sys.argv[3])
CT = 'char' if S == 's8' else 'unsigned char'
T = f'{S}'
V16 = 'int8x16_t' if S == 's8' else 'uint8x16_t'
ARR = 'CharArray' if S == 's8' else 'UCharArray'
LO, HI = ('-128', '127') if S == 's8' else ('0', '255')
K = f'xnn_{S}_vclamp_ukernel__neon_u64'
PAR = f'xnn_{S}_minmax_params'


def vstores(name, v):
    return ' * '.join(f'store(&({name}.s{k}),{CT},{v})' for k in range(16))


# kernel text: from the function definition on
body = src[src.index('void xnn_'):]

PURE = ('0 < batch@pre && batch@pre + 15 <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && params == params@pre && '
        f'{LO} <= lo && lo <= {HI} && {LO} <= hi && hi <= {HI}')
PI = 'int' if S == 's8' else 'unsigned int'
PARAMS = f'store(&(params->scalar.min), {PI}, lo) * store(&(params->scalar.max), {PI}, hi)'
VOUT = f'{vstores("voutput_max", "hi")} * {vstores("voutput_min", "lo")}'
IN = f'{ARR}::full(input@pre, batch@pre + 15, L)'


def aout(k):
    return f'a_out(lo, hi, batch@pre, L, {k})'


contract = f'''/*@ With (L : list Z) (lo : Z) (hi : Z)
    Require 0 < batch && batch + 15 <= 9223372036854775807 && input != 0 && output != 0 &&
            {LO} <= lo && lo <= {HI} && {LO} <= hi && hi <= {HI} &&
            {ARR}::full(input, batch + 15, L) * {ARR}::undef_full(output, batch) *
            store(&(params->scalar.min), {PI}, lo) * store(&(params->scalar.max), {PI}, hi)
    Ensure {ARR}::full(input@pre, batch@pre + 15, L) * {ARR}::full(output@pre, batch@pre, {aout("batch@pre")}) *
           store(&(params@pre->scalar.min), {PI}, lo) * store(&(params@pre->scalar.max), {PI}, hi) */'''

inv1 = f'''/*@ Inv Assert exists (q:Z), {PURE} && 0 <= q && 64 * q <= batch@pre && batch == batch@pre - 64 * q &&
      input == input@pre + 64 * q && output == output@pre + 64 * q &&
      {IN} * {ARR}::full(output@pre, 64 * q, {aout("64 * q")}) * {ARR}::undef_full(output, batch) * {PARAMS} * {VOUT} */'''
inv2 = f'''/*@ Inv Assert exists (q:Z) (k:Z), {PURE} && 0 <= q && 0 <= k && 64 * q + 8 * k <= batch@pre && batch == batch@pre - 64 * q - 8 * k &&
      batch + 8 * k < 64 && input == input@pre + 64 * q + 8 * k && output == output@pre + 64 * q + 8 * k &&
      {IN} * {ARR}::full(output@pre, 64 * q + 8 * k, {aout("64 * q + 8 * k")}) * {ARR}::undef_full(output, batch) * {PARAMS} * {VOUT} */'''
assert0 = f'''/*@ Assert {PURE.replace("params == params@pre && ", "params == params@pre && ")} && batch == batch@pre && input == input@pre && output == output@pre && batch % sizeof({CT}) == 0 &&
      {IN} * {ARR}::undef_full(output, batch) * {PARAMS} */'''


def sub(text, old, new, count=1):
    assert text.count(old) >= 1, old
    return text.replace(old, new, count)


body = sub(body, 'XNN_OOB_READS\n{', 'XNN_OOB_READS\n' + contract + '\n{')
body = sub(body, '  assert(batch % sizeof(int8_t) == 0);' if S == 's8' else '  assert(batch % sizeof(uint8_t) == 0);',
           '  ' + assert0 + '\n' + ('  assert(batch % sizeof(int8_t) == 0);' if S == 's8' else '  assert(batch % sizeof(uint8_t) == 0);'))
body = sub(body, '  for (; batch >= 64; batch -= 64) {', '  ' + inv1 + '\n  for (; batch >= 64; batch -= 64) {')
body = sub(body, '  for (; batch >= 8; batch -= 8) {', '  ' + inv2 + '\n  for (; batch >= 8; batch -= 8) {')
# loads: bind the With-variables of the load contracts
ld = 'vld1q_' + S + '(input)'
body = body.replace(ld + ';', ld + ' /*@ where base=input@pre,count=batch@pre+15,idx=input-input@pre,L=L */;')
ld8 = 'vld1_' + S + '(input)'
body = body.replace(ld8 + ';', ld8 + ' /*@ where base=input@pre,count=batch@pre+15,idx=input-input@pre,L=L */;')
out.write_text(f'#include "frontend_{S}.h"\n\n' + body)
