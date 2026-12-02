#!/usr/bin/env python3
"""Add only annotations to the rule tool output."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--vlen',type=int,choices=[128,256,512],required=True);a=p.parse_args()
out=a.out;out.mkdir(parents=True,exist_ok=False);cap=a.vlen//8
s=a.lowered.read_text();s=s[s.index('void test_rvv('):];original=s
contract='''/*@ With (X : list fp32) (Y : list fp32) (vf : Z -> Z)
 Require 0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
 vsl_ok(CAP, vf) &&
 FloatArray::full(input_a, batch / 4, X) * FloatArray::full(input_b, batch / 4, Y) *
 FloatArray::undef_full(output, batch / 4)
 Ensure FloatArray::full(input_a@pre, batch@pre / 4, X) * FloatArray::full(input_b@pre, batch@pre / 4, Y) *
 FloatArray::full(output@pre, batch@pre / 4, min_values(batch@pre / 4, X, Y)) */
'''.replace('CAP',str(cap))
i=s.index('{');s=s[:i]+contract+s[i:]
inv='''/*@ Inv exists (VA : list Z) (VB : list Z),
 batch == batch@pre && n == batch@pre / 4 && 0 < n &&
 vsl_ok(CAP, vf) && 1 <= vl && vl <= CAP && vl <= i && i <= n &&
 p_a == input_a@pre + i * sizeof(float) && p_b == input_b@pre + i * sizeof(float) &&
 p_out == output@pre + (i - vl) * sizeof(float) &&
 Zlength(X) == n && Zlength(Y) == n && Zlength(VA) == CAP && Zlength(VB) == CAP &&
 active(vl, VA, sublist(i-vl, i, X)) && active(vl, VB, sublist(i-vl, i, Y)) &&
 FloatArray::full(input_a@pre, n, X) * FloatArray::full(input_b@pre, n, Y) *
 UIntArray::full(va.s, CAP, VA) * UIntArray::full(vb.s, CAP, VB) *
 FloatArray::full(output@pre, i-vl, min_values(i-vl, X, Y)) *
 FloatArray::undef_full(p_out, n-i+vl) */
'''.replace('CAP',str(cap))
s=s.replace('  while (i < n) {',inv+'  while (i < n) {')
for n in ['n','n - i']:s=s.replace('__riscv_vsetvl_e32m4('+n+');','__riscv_vsetvl_e32m4('+n+') /*@ where vf = vf */;')
for name,base,vals in [('a','input_a','X'),('b','input_b','Y')]:
 for vec,vl in [('v'+name,'vl'),('v'+name+'_next','next_vl')]:
  needle=f'qcp_p_vle32_v_f32m4(&{vec}, p_{name}, {vl});'
  assert s.count(needle)==1
  s=s.replace(needle,needle[:-1]+f' /*@ where b = {base}@pre, n = n, L = {vals} */;')
def tokens(s):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
assert tokens(s)==tokens(original)
header=(a.lib/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()
extra='''
/*@ include strategies "c26_array.strategies" */
/*@ Import Coq Require Import C26.RvvLane */
/*@ Import Coq Require Import C26Layout@VLEN@.Layout */
/*@ Extern Coq (min_values : Z -> list fp32 -> list fp32 -> list fp32)
               (active : Z -> list Z -> list fp32 -> Prop) */
struct xnn_f32_default_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''
extra=extra.replace('@VLEN@',str(a.vlen))
(out/'kernel.c').write_text(header+extra+s)
(out/'layout').mkdir()
(out/'layout/Layout.v').write_text('From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\nDefinition UndefStructPredvfloat32m4_t (p:Z):Assertion := UIntArray.undef_full &(p # \"vfloat32m4_t\" ->ₛ \"s\") '+str(cap)+'.\n')
(out/'contract.txt').write_text(contract)
