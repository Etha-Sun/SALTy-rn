#!/usr/bin/env python3
"""Add proof comments to rule-tool output, verifying execution tokens unchanged."""
import sys,re
from pathlib import Path
LIB=Path(sys.argv.pop(1)).resolve()
side,source,dest=sys.argv[1:]; out=Path(dest);out.mkdir(parents=True,exist_ok=False)
arm=side=='neon'; vlen=128 if arm else int(side); N=vlen//4
name='test_neon' if arm else 'test_rvv'
s=Path(source).read_text(); s=s[s.index('void '+name+'('):]; original=s
need='''0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
 FloatArray::full(input_a, batch / 4, X) * FloatArray::full(input_b, batch / 4, B) *
 FloatArray::undef_full(output, batch / 4)'''
if arm: need+=' * FloatArray::undef_full(input_a + batch / 4, 3) * FloatArray::undef_full(input_b + batch / 4, 3)'
else: need+=f' && vsl_ok({N}, vf)'
ensure='''FloatArray::full(input_a@pre, batch@pre / 4, X) *
 FloatArray::full(input_b@pre, batch@pre / 4, B) *
 FloatArray::full(output@pre, batch@pre / 4, neon_min_values(@ARM@, batch@pre / 4, X, B))'''.replace('@ARM@','1' if arm else '0')
if arm:ensure+=' * FloatArray::undef_full(input_a@pre + batch@pre / 4, 3) * FloatArray::undef_full(input_b@pre + batch@pre / 4, 3)'
contract='/*@ With (X : list fp32) (B : list fp32) '+('' if arm else '(vf : Z -> Z)')+'\nRequire '+need+'\nEnsure '+ensure+' */\n'
i=s.index('{');s=s[:i]+contract+s[i:]
if arm:
 inv='''/*@ Inv exists k,
 k == batch@pre / 4 - batch / 4 && 0 <= batch && batch <= batch@pre && batch % 4 == 0 &&
 Zlength(X) == batch@pre / 4 && Zlength(B) == batch@pre / 4 &&
 input_a == input_a@pre + k * sizeof(float) && input_b == input_b@pre + k * sizeof(float) &&
 output == output@pre + k * sizeof(float) &&
 FloatArray::mixed_full(input_a@pre, batch@pre / 4 + 3, some_pre(X, 3)) *
 FloatArray::mixed_full(input_b@pre, batch@pre / 4 + 3, some_pre(B, 3)) *
 FloatArray::full(output@pre, k, neon_min_values(1, k, X, B)) *
 FloatArray::undef_full(output, batch / 4) */
'''
 anchor='  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {'
 for ptr,vec,L in [('input_a','va','X'),('input_b','vb','B')]:
  needle=f'qcpo_vld1q_f32(&{vec}, {ptr});'
  s=s.replace(needle,needle[:-1]+f' /*@ where base = {ptr}@pre, n = batch@pre / 4 + 3, idx = batch@pre / 4 - batch / 4, S = some_pre({L}, 3) */;')
else:
 inv='''/*@ Inv exists k,
 k == batch@pre / 4 - n && 0 <= n && n <= batch@pre / 4 && batch == batch@pre &&
 vlmax == @N@ && vsl_ok(@N@, vf) && Zlength(X) == batch@pre / 4 && Zlength(B) == batch@pre / 4 &&
 input_a == input_a@pre + k * sizeof(float) && input_b == input_b@pre + k * sizeof(float) &&
 output == output@pre + k * sizeof(float) &&
 FloatArray::full(input_a@pre, batch@pre / 4, X) *
 FloatArray::full(input_b@pre, batch@pre / 4, B) *
 FloatArray::full(output@pre, k, neon_min_values(0, k, X, B)) *
 FloatArray::undef_full(output, n) */
'''.replace('@N@',str(N))
 anchor='  while (n >= vlmax) {'
 s=s.replace('__riscv_vsetvl_e32m8(n);','__riscv_vsetvl_e32m8(n) /*@ where vf = vf */;')
 for vl in ['vlmax','vl']:
  for ptr,vec,L in [('input_a','va','X'),('input_b','vb','B')]:
   needle=f'qcp_p_vle32_v_f32m8(&{vec}, {ptr}, {vl});'
   s=s.replace(needle,needle[:-1]+f' /*@ where b = {ptr}@pre, n = batch@pre / 4, L = {L} */;')
assert anchor in s;s=s.replace(anchor,inv+anchor)
def tokens(s):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
assert tokens(s)==tokens(original)
header=(LIB/('neon/neon_contracts.h' if arm else f'rvv/rvv_contracts_vlen{vlen}.h')).read_text()
extra='''
/*@ Import Coq Require Import C26.KernelModel */
/*@ Import Coq Require Import @LAYOUT@.Layout */
/*@ Extern Coq (neon_min_values : bool -> Z -> list fp32 -> list fp32 -> list fp32) */
/*@ include strategies "c26_array.strategies" */
struct xnn_f32_default_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''.replace('@LAYOUT@','C26NeonLayout' if arm else 'C26Layout'+str(vlen))
if arm:extra+='/*@ include strategies "neon_array.strategies" */\n'
# QCP booleans use Coq constructors, supplied by an explicit Extern declaration.
# Use integer selector in the local function instead for portable front-end syntax.
extra=extra.replace('bool -> Z','Z -> Z')
(out/'kernel.c').write_text('#include "'+str(LIB/('neon/neon_contracts.h' if arm else f'rvv/rvv_contracts_vlen{vlen}.h'))+'"\n'+extra+s)
(out/'contract.txt').write_text(contract)
layout='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
'''
for typ,n in ([('float32x4_t',4),('float32x2_t',2)] if arm else [('vfloat32m8_t',N)]):
 layout+=f'Definition UndefStructPred{typ} (p : Z) : Assertion := UIntArray.undef_full &(p # "{typ}" ->ₛ "s") {n}.\n'
(out/'layout').mkdir();(out/'layout/Layout.v').write_text(layout)
