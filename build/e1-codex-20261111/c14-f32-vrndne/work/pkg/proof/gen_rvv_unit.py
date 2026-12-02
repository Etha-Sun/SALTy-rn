#!/usr/bin/env python3
"""Add contracts and invariant comments to the approved tool output; never rewrite the body."""
from pathlib import Path
import re
import sys

PKG = Path(__file__).resolve().parents[1]
LIB = Path('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6')
vlen, lowered, out = int(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
assert vlen in (128, 256, 512)
out.mkdir(parents=True, exist_ok=False)
fn = lowered.read_text()
fn = fn[fn.index('void test_rvv('):]
i = fn.index('{')
contract = '''/*@ With (X : list fp32) (vf : Z -> Z)
    Require 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
      vsl_ok(@N@, vf) &&
      FloatArray::full(input, batch / 4, X) * FloatArray::undef_full(output, batch / 4)
    Ensure FloatArray::full(input@pre, batch@pre / 4, X) *
      FloatArray::full(output@pre, batch@pre / 4, rnd_rvv_values(batch@pre / 4, X)) */
'''.replace('@N@', str(vlen//4))
fn = fn[:i]+contract+fn[i:]
invariant = '''/*@ Inv exists k,
      k == batch@pre / 4 - n && 0 <= n && n <= batch@pre / 4 &&
      batch == batch@pre && batch % 4 == 0 && vlmax == @N@ &&
      vsl_ok(@N@, vf) && Zlength(X) == batch@pre / 4 &&
      input == input@pre + k * sizeof(float) &&
      output == output@pre + k * sizeof(float) &&
      FloatArray::full(input@pre, k, sublist(0, k, X)) *
      FloatArray::full(input, n, sublist(k, batch@pre / 4, X)) *
      FloatArray::full(output@pre, k, rnd_rvv_values(k, X)) *
      FloatArray::undef_full(output, n) */
'''.replace('@N@', str(vlen//4))
anchor = '  for (; n >= vlmax; n -= vlmax) {'
assert fn.count(anchor) == 1
fn = fn.replace(anchor, invariant+anchor)
fn = fn.replace('__riscv_vsetvl_e32m8(n);',
                '__riscv_vsetvl_e32m8(n) /*@ where vf = vf */;')
for vl in ['vlmax', 'vl']:
    needle = 'qcp_p_vle32_v_f32m8(&vx, input, '+vl+');'
    assert fn.count(needle) == 1
    fn = fn.replace(needle, needle[:-1] +
        ' /*@ where b = input, n = n, L = sublist(batch@pre / 4 - n, batch@pre / 4, X) */;')
def tokens(s):
    s = re.sub(r'/\*.*?\*/|//[^\n]*', '', s, flags=re.S)
    return re.findall(r'\w+|[^\s\w]', s)
original = lowered.read_text()
original = original[original.index('void test_rvv('):]
assert tokens(original) == tokens(fn)
header = (LIB/f'rvv/rvv_contracts_vlen{vlen}.h').read_text()
layout = ['From Coq Require Import ZArith String.',
          'From SimpleC.SL Require Import Mem SeparationLogic.',
          'Import Snaive_C_Rules64.', 'Local Open Scope string_scope.',
          'Local Open Scope sac.']
for typ, cell in [('vfloat32m8_t','unsigned int'), ('vint32m8_t','unsigned int'),
                  ('vbool4_t','unsigned char')]:
    match = re.search(r'typedef struct '+typ+r' \{ '+cell+r' s\[(\d+)\]; \} '+typ+r';',header)
    assert match and int(match.group(1)) == vlen//4
    arr = 'UIntArray' if cell=='unsigned int' else 'UCharArray'
    layout.append(f'Definition UndefStructPred{typ} (p : Z) : Assertion :=\n'
                  f'  {arr}.undef_full &(p # "{typ}" ->ₛ "s") {vlen//4}.')
(out/'layout').mkdir()
(out/'layout/Layout.v').write_text('\n'.join(layout)+'\n')
extra = '''
/*@ Import Coq Require Import C14.RvvLane */
/*@ Import Coq Require Import C14Layout@V@.Layout */
/*@ Extern Coq (rnd_rvv_values : Z -> list fp32 -> list fp32) */
/*@ include strategies "c14_array.strategies" */
struct xnn_f32_default_params { char unused; };
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''.replace('@V@', str(vlen))
(out/'kernel.c').write_text(header+extra+fn)
(out/'contract.txt').write_text(contract)
print('VLEN',vlen,'additions-only token check passed')
