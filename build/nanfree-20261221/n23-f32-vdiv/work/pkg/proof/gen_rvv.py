#!/usr/bin/env python3
"""Add proof comments to the pinned deterministic lowering output."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--vlen',type=int,choices=[128,256,512],required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
N=a.vlen//8
s=a.lowered.read_text();s=s[s.index('void test_rvv('):];original=s
contract='''/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
 vsl_ok(@N@, vf) && div_len(batch / 4, X, Y) &&
 FloatArray::full(input_a, batch / 4 + 3, X) *
 FloatArray::full(input_b, batch / 4 + 3, Y) * FloatArray::undef_full(output, batch / 4)
 Ensure FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4, div_values(batch@pre / 4, X, Y)) */
'''.replace('@N@',str(N))
s=s[:s.index('{')]+contract+s[s.index('{'):]
inv='''/*@ Inv exists (Ta Tb : list Z),
 0 <= n && vlmax == @N@ && @N@ <= batch@pre / 4 - n &&
 batch == batch@pre && batch@pre > 0 && batch@pre % 4 == 0 &&
 Zlength(Ta) == 0 && Zlength(Tb) == 0 &&
 input_a == input_a@pre + (batch@pre / 4 - n) * sizeof(float) &&
 input_b == input_b@pre + (batch@pre / 4 - n) * sizeof(float) &&
 output == output@pre + (batch@pre / 4 - n - @N@) * sizeof(float) &&
 vsl_ok(@N@, vf) && div_len(batch@pre / 4, X, Y) &&
 FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4 - n - @N@,
 div_values(batch@pre / 4 - n - @N@, X, Y)) *
 FloatArray::undef_full(output, n + @N@) *
 UIntArray::full(va.s, @N@, app(rv_vle_f32_list(@N@, sublist(batch@pre / 4 - n - @N@, batch@pre / 4 + 3, X)), Ta)) *
 UIntArray::full(vb.s, @N@, app(rv_vle_f32_list(@N@, sublist(batch@pre / 4 - n - @N@, batch@pre / 4 + 3, Y)), Tb)) */
'''.replace('@N@',str(N))
assert s.count('    while (n >= vlmax) {')==1
s=s.replace('    while (n >= vlmax) {',inv+'    while (n >= vlmax) {')
tail='''/*@ Inv
 0 <= n && n < @N@ && n <= batch@pre / 4 && vlmax == @N@ &&
 batch == batch@pre && batch@pre > 0 && batch@pre % 4 == 0 &&
 input_a == input_a@pre + (batch@pre / 4 - n) * sizeof(float) &&
 input_b == input_b@pre + (batch@pre / 4 - n) * sizeof(float) &&
 output == output@pre + (batch@pre / 4 - n) * sizeof(float) &&
 vsl_ok(@N@, vf) && div_len(batch@pre / 4, X, Y) &&
 FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4 - n, div_values(batch@pre / 4 - n, X, Y)) *
 FloatArray::undef_full(output, n) */
'''.replace('@N@',str(N))
assert s.count('  while (n > 0) {')==1
s=s.replace('  while (n > 0) {',tail+'  while (n > 0) {')
s=s.replace('__riscv_vsetvl_e32m4(n);','__riscv_vsetvl_e32m4(n) /*@ where vf = vf */;')
for side,mod in [('a','X'),('b','Y')]:
 pattern=r'(qcp_p_vle32_v_f32m4\(&\w+, input_'+side+r', (?:vlmax|vl)\));'
 s,count=re.subn(pattern,lambda m:m.group(1)+f' /*@ where b = input_{side}@pre, n = batch@pre / 4 + 3, L = {mod} */;',s)
 assert count==3
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(original)
layout='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvfloat32m4_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "vfloat32m4_t" ->ₛ "s") @N@.
'''.replace('@N@',str(N))
(a.out/'layout').mkdir();(a.out/'layout/Layout.v').write_text(layout)
extra='''/*@ Import Coq Require Import C23.Model */
/*@ Import Coq Require Import C23Layout@V@.Layout */
/*@ Extern Coq (div_values : Z -> list fp32 -> list fp32 -> list fp32)
 (div_len : Z -> list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c23_array.strategies" */
struct xnn_f32_default_params { char unused; };
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''.replace('@V@',str(a.vlen))
(a.out/'kernel.c').write_text((a.lib/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()+extra+s)
