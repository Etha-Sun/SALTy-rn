#!/usr/bin/env python3
"""Insert annotations only into deterministic RVV lowering output."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--vlen',type=int,choices=[128,256,512],required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
N=a.vlen//4
s=a.lowered.read_text();s=s[s.index('void test_rvv('):];original=s
contract='''/*@ With (X : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input != 0 && output != 0 &&
 vsl_ok(@N@, vf) && sqrt_ok(batch / 4, X) &&
 FloatArray::full(input, batch / 4 + 3, X) * FloatArray::undef_full(output, batch / 4)
 Ensure FloatArray::full(input@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(output@pre, batch@pre / 4, sqrt_values(batch@pre / 4, X)) */
'''.replace('@N@',str(N))
s=s[:s.index('{')]+contract+s[s.index('{'):]
inv='''/*@ Inv exists (Ta : list Z),
 1 <= vl && vl <= @N@ && vl <= i && i <= n && n == batch@pre / 4 &&
 batch == batch@pre && batch@pre > 0 && batch@pre % 4 == 0 &&
 input == input@pre && output == output@pre &&
 Zlength(Ta) == @N@ - vl && vsl_ok(@N@, vf) && sqrt_ok(batch@pre / 4, X) &&
 FloatArray::full(input@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(output@pre, i-vl, sqrt_values(i-vl, X)) *
 FloatArray::undef_full(output@pre + (i-vl)*sizeof(float), n-i+vl) *
 UIntArray::full(vx.s, @N@, app(rv_vle_f32_list(vl, sublist(i-vl, batch@pre / 4 + 3, X)), Ta)) */
'''.replace('@N@',str(N))
assert s.count('  while (i < n) {')==1;s=s.replace('  while (i < n) {',inv+'  while (i < n) {')
for expr in ['n','n - i']:
 s=s.replace(f'__riscv_vsetvl_e32m8({expr});',f'__riscv_vsetvl_e32m8({expr}) /*@ where vf = vf */;')
for var,vl in [('vx','vl'),('vx_next','next_vl')]:
 needle=f'qcp_p_vle32_v_f32m8(&{var}, input + i, {vl});'
 assert s.count(needle)==1
 s=s.replace(needle,needle[:-1]+' /*@ where b = input@pre, n = batch@pre / 4 + 3, L = X */;')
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
extra='''/*@ Import Coq Require Import C24.Model */
/*@ Import Coq Require Import C24Layout@V@.Layout */
/*@ Extern Coq (sqrt_values : Z -> list fp32 -> list fp32)
 (sqrt_ok : Z -> list fp32 -> Prop) */
/*@ include strategies "c19_array.strategies" */
struct xnn_f32_default_params { char unused; };
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''.replace('@V@',str(a.vlen))
(a.out/'kernel.c').write_text((a.lib/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()+extra+s)
