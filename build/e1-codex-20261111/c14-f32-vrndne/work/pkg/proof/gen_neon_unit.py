#!/usr/bin/env python3
"""Annotate the approved NEON output, preserving all body tokens."""
from pathlib import Path
import re
import sys

LIB = Path('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6')
lowered, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=False)
fn = lowered.read_text()
fn = fn[fn.index('void test_neon('):]
original = fn
contract = '''/*@ With (X : list fp32)
    Require 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
      FloatArray::full(input, batch / 4, X) *
      FloatArray::undef_full(input + batch / 4, 3) *
      FloatArray::undef_full(output, batch / 4)
    Ensure exists (Y : list fp32), neon_values(batch@pre / 4, X, Y) &&
      FloatArray::full(input@pre, batch@pre / 4, X) *
      FloatArray::undef_full(input@pre + batch@pre / 4, 3) *
      FloatArray::full(output@pre, batch@pre / 4, Y) */
'''
i = fn.index('{')
fn = fn[:i] + contract + fn[i:]
inv = '''/*@ Inv exists (k : Z) (Y : list fp32),
      k == (batch@pre / 4 - batch / 4) && 0 <= batch && batch <= batch@pre &&
      batch % 4 == 0 && Zlength(X) == batch@pre / 4 &&
      input == input@pre + k * sizeof(float) &&
      output == output@pre + k * sizeof(float) &&
      neon_values(k, X, Y) &&
      UIntArray::full(qcpv_h1.s, 4, n_vmovq_n_u32(1258291200)) *
      UIntArray::full(vmagic_number.s, 4, n_vreinterpretq_f32_u32(n_vmovq_n_u32(1258291200))) *
      FloatArray::mixed_full(input@pre, batch@pre / 4 + 3, some_pre(X, 3)) *
      FloatArray::full(output@pre, k, Y) *
      FloatArray::undef_full(output, batch / 4) */
'''
anchor = '  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {'
assert fn.count(anchor) == 1
fn = fn.replace(anchor, inv + anchor)
for vx in ['vx0123', 'vx']:
    needle = f'qcpo_vld1q_f32(&{vx}, input);'
    assert fn.count(needle) == 1
    fn = fn.replace(needle, needle[:-1] + ' /*@ where base = input@pre, n = batch@pre / 4 + 3, idx = (batch@pre / 4 - batch / 4), S = some_pre(X, 3) */;')
def tokens(s):
    return re.findall(r'\w+|[^\s\w]', re.sub(r'/\*.*?\*/|//[^\n]*', '', s, flags=re.S))
assert tokens(original) == tokens(fn)
layout = ['From Coq Require Import ZArith String.',
          'From SimpleC.SL Require Import Mem SeparationLogic.',
          'Import Snaive_C_Rules64.', 'Local Open Scope string_scope.', 'Local Open Scope sac.']
types = (LIB/'neon/neon_types.h').read_text()
for typ in ['float32x4_t', 'float32x2_t', 'uint32x4_t']:
    m = re.search(r'typedef struct ' + typ + r' \{ unsigned int s\[(\d+)\]; \} ' + typ + ';', types)
    assert m
    layout.append(f'Definition UndefStructPred{typ} (p : Z) : Assertion :=\n  UIntArray.undef_full &(p # "{typ}" ->ₛ "s") {m[1]}.')
(out/'layout').mkdir()
(out/'layout/Layout.v').write_text('\n'.join(layout)+'\n')
extra = '''
/*@ Import Coq Require Import C14.NeonLane */
/*@ Import Coq Require Import C14NeonLayout.Layout */
/*@ Extern Coq (neon_values : Z -> list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c14_array.strategies" */
/*@ include strategies "neon_array.strategies" */
struct xnn_f32_default_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''
(out/'kernel.c').write_text('#include "'+str(LIB/'neon/neon_contracts.h')+'"\n'+extra+fn)
(out/'contract.txt').write_text(contract)
print('NEON additions-only token check passed')
