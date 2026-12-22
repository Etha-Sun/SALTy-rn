#!/usr/bin/env python3
"""Add annotations to tool output and verify unchanged kernel tokens."""
from pathlib import Path
import re
import sys

PKG=Path(__file__).resolve().parents[1]
side, lowered, out=sys.argv[1],Path(sys.argv[2]),Path(sys.argv[3])
vlen=int(sys.argv[4]) if len(sys.argv)>4 else 128
out.mkdir(parents=True,exist_ok=False)
name='test_'+side
original=lowered.read_text().split('void '+name+'(',1)[1]
original='void '+name+'('+original
fn=original
common='''0 < batch && batch <= 18446744073709551615 && batch % 4 == 0 && input != 0 && output != 0 && Zlength(X) == batch / 4 &&
      store(&(params->scalar.slope), float, c) *
      FloatArray::full(input, batch / 4, X) * FloatArray::undef_full(input + batch / 4, 3) * FloatArray::undef_full(output, batch / 4)'''
post='''store(&(params@pre->scalar.slope), float, c) *
      FloatArray::full(input@pre, batch@pre / 4, X) * FloatArray::undef_full(input@pre + batch@pre / 4, 3) *
      FloatArray::full(output@pre, batch@pre / 4, lrelu_values(c, sublist(0, batch@pre / 4, X)))'''
if side=='neon':
    # NEON vmulq is a relation (NaN results are nondeterministic): the output list is related, not equal, to the RVV list.
    post='''exists (L : list fp32), lrelu_related(batch@pre / 4, c, X, L) &&
      store(&(params@pre->scalar.slope), float, c) *
      FloatArray::full(input@pre, batch@pre / 4, X) * FloatArray::undef_full(input@pre + batch@pre / 4, 3) *
      FloatArray::full(output@pre, batch@pre / 4, L)'''
contract='/*@ With (X : list fp32) (c : fp32)'+(' (vf : Z -> Z)' if side=='rvv' else '')+'\n    Require '+common+'\n    Ensure '+post+' */\n'
fn=fn.replace('{',contract+'{',1)
if side=='neon':
    inv='''/*@ Inv exists (k : Z) (L : list fp32),
      0 < batch@pre && batch@pre <= 18446744073709551615 && batch@pre % 4 == 0 && input@pre != 0 && output@pre != 0 && params == params@pre && Zlength(X) == batch@pre/4 && lrelu_related(k, c, X, L) && 0 <= k && 0 <= batch && batch % 4 == 0 && batch + 4*k == batch@pre &&
      input == input@pre + k*sizeof(float) && output == output@pre + k*sizeof(float) &&
      store(&(params->scalar.slope), float, c) *
      UIntArray::full(vslope.s, 4, n_vdupq_n_f32(c)) *
      FloatArray::mixed_full(input@pre, batch@pre / 4 + 3, some_pre(X,3)) *
      FloatArray::full(output@pre, k, L) *
      FloatArray::undef_full(output, batch/4) */
'''
    inv=inv.replace('exists (k : Z) (L : list fp32),','exists (k : Z) (L : list fp32), k == batch@pre / 4 - batch / 4 &&').replace('batch + 4*k == batch@pre','batch <= batch@pre')
    fn=fn.replace('  for (; batch >=',inv+'  for (; batch >=')
    fn=re.sub(r'(qcpo_vld1q_f32\(&\w+, input\))',r'\1 /*@ where base = input@pre, n = batch@pre / 4 + 3, idx = batch@pre/4-batch/4, S = some_pre(X,3) */',fn)
    header='#include "'+str(PKG/'contracts/neon/neon_contracts.h')+'"\n'
    types=(PKG/'contracts/neon/neon_types.h').read_text()
else:
    N=vlen//4
    inv='''/*@ Inv input == input@pre && output == output@pre && params == params@pre && slope == c && n >= vlmax && 0 <= i && i <= n && n == batch / 4 && batch == batch@pre &&
      0 < batch@pre && batch@pre <= 18446744073709551615 && batch@pre % 4 == 0 && input@pre != 0 && output@pre != 0 && vsl_ok(@N@,vf) && Zlength(X) == batch@pre/4 && vlmax == @N@ && n <= 4611686018427387903 &&
      store(&(params->scalar.slope), float, c) *
      FloatArray::full(input, n, X) * FloatArray::undef_full(input + n, 3) *
      FloatArray::full(output, i, lrelu_values(c, sublist(0, i, X))) *
      FloatArray::undef_full(output + i, n-i) */
'''.replace('@N@',str(N))
    fn=fn.replace('    for (; i +',inv+'    for (; i +')
    state=inv.replace('/*@ Inv','/*@ Assert').replace('*/','')
    
    fn=fn.replace('for (; i + 2 * vlmax <= n; i += 2 * vlmax) {','for (; i + 2 * vlmax <= n; i += 2 * vlmax) {'+state.replace('input == input@pre', 'i + 2*vlmax <= n && input == input@pre')+' */')
    state_after_loop=state.replace('input == input@pre','i + 2*vlmax > n && input == input@pre')
    fn=fn.replace('    if (i + vlmax <= n) {',state_after_loop+' */\n    if (i + vlmax <= n) {')
    fn=fn.replace('if (i + vlmax <= n) {','if (i + vlmax <= n) {'+state_after_loop.replace('input == input@pre', 'i + vlmax <= n && input == input@pre')+' */')
    fn=fn.replace('    if (i < n) {',state.replace('input == input@pre','n < i + vlmax && input == input@pre')+' */\n    if (i < n) {')
    fn=fn.replace('__riscv_vsetvl_e32m8(n);','__riscv_vsetvl_e32m8(n) /*@ where vf = vf */;')
    # Only QCP annotations are inserted; the source body is never edited.
    contract=contract.replace('input != 0 && output != 0 &&','input != 0 && output != 0 && vsl_ok('+str(N)+', vf) &&')
    fn=fn.replace('input != 0 && output != 0 &&','input != 0 && output != 0 && vsl_ok('+str(N)+', vf) &&',1)
    fn=re.sub(r'(qcp_p_vle32_v_f32m8\([^;]+\))',r'\1 /*@ where b = input, n = n, L = X */',fn)
    header=(PKG/f'contracts/rvv/rvv_contracts_vlen{vlen}.h').read_text()
    types=header
def tokens(t):
    return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(original)==tokens(fn)
layout=['From Coq Require Import ZArith String.',
        'From SimpleC.SL Require Import Mem SeparationLogic.',
        'Import Snaive_C_Rules64. Local Open Scope string_scope. Local Open Scope sac.']
used=set(re.findall(r'\b(?:float32x\d_t|u?int32x\d_t|v\w+_t)\b',fn))
for typ,cell,n in re.findall(r'typedef struct (\w+) \{ (unsigned int|unsigned char) s\[(\d+)\]; \} \w+;',types):
    if typ not in used: continue
    arr='UIntArray' if cell=='unsigned int' else 'UCharArray'
    layout.append(f'Definition UndefStructPred{typ} (p:Z):Assertion := {arr}.undef_full &(p # "{typ}" ->ₛ "s") {n}.')
(out/'Layout.v').write_text('\n'.join(layout)+'\n')
extra='''
/*@ Import Coq Require Import C27.Model */
/*@ Import Coq Require Import C27Layout.Layout */
/*@ Extern Coq (lrelu_values : fp32 -> list fp32 -> list fp32)
 (lrelu_related : Z -> fp32 -> list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c14_array.strategies" */
struct xnn_f32_lrelu_params { struct { float slope; } scalar; };
#define XNN_OOB_READS
#define assert(x) qcp_assert(x)
#define NULL ((void*)0)
'''
if side=='neon': extra+='/*@ include strategies "neon_array.strategies" */\nvoid qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;\n'
(out/'kernel.c').write_text(header+extra+fn)
(out/'contract.txt').write_text(contract)
print('additions-only token check passed',side,vlen)
