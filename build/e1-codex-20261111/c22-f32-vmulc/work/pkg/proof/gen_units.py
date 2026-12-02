#!/usr/bin/env python3
"""Attach proof comments to approved lowering output; compare C tokens exactly."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--isa',choices=['neon','rvv'],required=True);p.add_argument('--vlen',type=int,default=128);a=p.parse_args()
out=a.out;out.mkdir(parents=True,exist_ok=False);lib=a.lib.resolve();n=a.vlen//4
text=a.lowered.read_text();text=text[text.index('void test_'+a.isa+'('):];orig=text
if a.isa=='rvv':
    contract='''/*@ With (X : list fp32) (B : list fp32) (vf : Z -> Z)
    Require 0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
      vsl_ok(@N@, vf) && Zlength(X) == batch / 4 && Zlength(B) == 1 &&
      FloatArray::full(input_a, batch / 4, X) * FloatArray::full(input_b, 1, B) * FloatArray::undef_full(output, batch / 4)
    Ensure FloatArray::full(input_a@pre, batch@pre / 4, X) * FloatArray::full(input_b@pre, 1, B) *
      FloatArray::full(output@pre, batch@pre / 4, mul_values(batch@pre / 4, X, B[0])) */
'''.replace('@N@',str(n))
    inv='''/*@ Inv exists k,
      k == batch@pre / 4 - n && 0 <= n && n <= batch@pre / 4 &&
      batch == batch@pre && batch % 4 == 0 && vlmax == @N@ && b == B[0] &&
      vsl_ok(@N@, vf) && Zlength(X) == batch@pre / 4 && Zlength(B) == 1 &&
      a_ptr == input_a@pre + k * sizeof(float) && o_ptr == output@pre + k * sizeof(float) &&
      input_a == input_a@pre && input_b == input_b@pre && output == output@pre &&
      FloatArray::full(input_a@pre, batch@pre / 4, X) * FloatArray::full(input_b@pre, 1, B) *
      FloatArray::full(output@pre, k, mul_values(k, X, B[0])) * FloatArray::undef_full(o_ptr, n) */
'''.replace('@N@',str(n))
    anchor='  while (n >= vlmax) {'
    text=text.replace(anchor,inv+anchor)
    for var,vl in [('va','vlmax'),('va_tail','vlt')]:
        needle=f'qcp_p_vle32_v_f32m8(&{var}, a_ptr, {vl});'
        assert text.count(needle)==1
        text=text.replace(needle,needle[:-1]+' /*@ where b = input_a@pre, n = batch@pre / 4, L = X */;')
    text=text.replace('__riscv_vsetvl_e32m8(n);','__riscv_vsetvl_e32m8(n) /*@ where vf = vf */;')
    contract=contract.replace('(B : list fp32)', '(c : fp32)').replace(' && Zlength(B) == 1', '').replace('FloatArray::full(input_b, 1, B)', 'store(input_b, float, c)').replace('FloatArray::full(input_b@pre, 1, B)', 'store(input_b@pre, float, c)').replace('B[0]', 'c')
    inv=inv.replace(' && Zlength(B) == 1', '').replace('FloatArray::full(input_b@pre, 1, B)', 'store(input_b@pre, float, c)').replace('B[0]', 'c')
    # The invariant already attached above is changed only inside comments.
    text=text.replace(' && Zlength(B) == 1', '').replace('FloatArray::full(input_b@pre, 1, B)', 'store(input_b@pre, float, c)').replace('B[0]', 'c')
    header=f'#include "{lib}/rvv/rvv_contracts_vlen{a.vlen}.h"\n'
    extra='''
#define assert(c) qcp_assert(c)
#define NULL ((void *)0)
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''
    types=[('vfloat32m8_t',n)]
else:
    contract='''/*@ With (X : list fp32) (B : list fp32)
    Require 0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
      Zlength(X) == batch / 4 && Zlength(B) == 1 &&
      FloatArray::full(input_a, batch / 4, X) * FloatArray::undef_full(input_a + batch / 4, 3) *
      FloatArray::full(input_b, 1, B) * FloatArray::undef_full(output, batch / 4)
    Ensure exists (Y : list fp32), mul_related(batch@pre / 4, X, B[0], Y) &&
      FloatArray::full(input_a@pre, batch@pre / 4, X) * FloatArray::undef_full(input_a@pre + batch@pre / 4, 3) *
      FloatArray::full(input_b@pre, 1, B) * FloatArray::full(output@pre, batch@pre / 4, Y) */
'''
    inv='''/*@ Inv exists (k : Z) (Y : list fp32),
      k == batch@pre / 4 - batch / 4 && 0 <= batch && batch <= batch@pre && batch % 4 == 0 &&
      Zlength(X) == batch@pre / 4 && Zlength(B) == 1 &&
      input_a == input_a@pre + k * sizeof(float) && output == output@pre + k * sizeof(float) &&
      input_b == input_b@pre && mul_related(k, X, B[0], Y) &&
      UIntArray::full(vb.s, 4, n_vld1q_dup_f32(B)) *
      FloatArray::mixed_full(input_a@pre, batch@pre / 4 + 3, some_pre(X, 3)) *
      FloatArray::full(input_b@pre, 1, B) * FloatArray::full(output@pre, k, Y) * FloatArray::undef_full(output, batch / 4) */
'''
    anchor='  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {'
    text=text.replace(anchor,inv+anchor)
    text=text.replace('qcpo_vld1q_dup_f32(&vb, input_b);', 'qcpo_vld1q_dup_f32(&vb, input_b) /*@ where base = input_b@pre, n = 1, idx = 0, L = B */;')
    needle='qcpo_vld1q_f32(&va, input_a);'
    assert text.count(needle)==2
    text=text.replace(needle,needle[:-1]+' /*@ where base = input_a@pre, n = batch@pre / 4 + 3, idx = batch@pre / 4 - batch / 4, S = some_pre(X, 3) */;')
    header=f'#include "{lib}/neon/neon_contracts.h"\n'
    extra='''
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
/*@ include strategies "neon_array.strategies" */
'''
    types=[('float32x4_t',4),('float32x2_t',2)]
pos=text.index('{');text=text[:pos]+contract+text[pos:]
def tokens(s):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
assert tokens(orig)==tokens(text),'Body token mismatch'
layout=['From Coq Require Import ZArith String.','From SimpleC.SL Require Import Mem SeparationLogic.','Import Snaive_C_Rules64.','Local Open Scope string_scope.','Local Open Scope sac.']
for typ,lanes in types:layout.append(f'Definition UndefStructPred{typ} (p : Z) : Assertion := UIntArray.undef_full &(p # "{typ}" ->ₛ "s") {lanes}.')
(out/'layout').mkdir();(out/'layout/Layout.v').write_text('\n'.join(layout)+'\n')
layout_ns='C22Layout'+a.isa+str(a.vlen)
extra+='''
struct xnn_f32_default_params { char nothing; };
/*@ Import Coq Require Import C22.Model */
/*@ Import Coq Require Import @LAYOUT@.Layout */
/*@ Extern Coq (mul_values : Z -> list fp32 -> fp32 -> list fp32)
    (mul_related : Z -> list fp32 -> fp32 -> list fp32 -> Prop) */
/*@ include strategies "c14_array.strategies" */
'''.replace('@LAYOUT@',layout_ns)
(out/'kernel.c').write_text(header+extra+text);(out/'contract.txt').write_text(contract)
print('C token equality passed',a.isa,a.vlen)
