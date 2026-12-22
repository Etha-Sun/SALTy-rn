#!/usr/bin/env python3
"""Insert proof comments into deterministic m8 lowering without changing C tokens."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--vlen',type=int,choices=[128,256,512],required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
N=a.vlen//4
s=a.lowered.read_text();s=s[s.index('void test_rvv('):];original=s
contract='''/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
 vsl_ok(@N@, vf) && Zlength(X) == batch / 4 + 3 && Zlength(Y) == batch / 4 + 3 &&
 FloatArray::full(input_a, batch / 4 + 3, X) *
 FloatArray::full(input_b, batch / 4 + 3, Y) * FloatArray::undef_full(output, batch / 4)
 Ensure FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4, sub_values(batch@pre / 4, X, Y)) */
'''.replace('@N@',str(N))
s=s[:s.index('{')]+contract+s[s.index('{'):]
inv='''/*@ Inv
 0 <= n && n <= batch@pre / 4 && vlmax == @N@ &&
 batch == batch@pre && batch@pre > 0 && batch@pre % 4 == 0 &&
 input_a == input_a@pre + (batch@pre / 4 - n) * sizeof(float) &&
 input_b == input_b@pre + (batch@pre / 4 - n) * sizeof(float) &&
 output == output@pre + (batch@pre / 4 - n) * sizeof(float) &&
 vsl_ok(@N@, vf) && Zlength(X) == batch@pre / 4 + 3 && Zlength(Y) == batch@pre / 4 + 3 &&
 FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4 - n, sub_values(batch@pre / 4 - n, X, Y)) *
 FloatArray::undef_full(output, n) */
'''.replace('@N@',str(N))
anchor='  for (; n >= vlmax; n -= vlmax) {'
assert s.count(anchor)==1;s=s.replace(anchor,inv+anchor)
s=s.replace('__riscv_vsetvl_e32m8(n);','__riscv_vsetvl_e32m8(n) /*@ where vf = vf */;')
for side,mod in [('a','X'),('b','Y')]:
 for vl in ['vlmax','vl']:
  needle=f'qcp_p_vle32_v_f32m8(&v{side}, input_{side}, {vl});'
  assert s.count(needle)==1
  s=s.replace(needle,needle[:-1]+f' /*@ where b = input_{side}@pre, n = batch@pre / 4 + 3, L = {mod} */;')
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(original)
layout='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvfloat32m8_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "vfloat32m8_t" ->ₛ "s") @N@.
'''.replace('@N@',str(N))
(a.out/'layout').mkdir();(a.out/'layout/Layout.v').write_text(layout)
extra='''/*@ Import Coq Require Import C20.Model */
/*@ Import Coq Require Import C20Layout@V@.Layout */
/*@ Extern Coq (sub_values : Z -> list fp32 -> list fp32 -> list fp32) */
/*@ include strategies "c20_array.strategies" */
struct xnn_f32_default_params { char unused; };
#define XNN_OOB_READS
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''.replace('@V@',str(a.vlen))
(a.out/'kernel.c').write_text((a.lib/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()+extra+s)
