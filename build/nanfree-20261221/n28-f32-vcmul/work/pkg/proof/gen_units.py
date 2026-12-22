#!/usr/bin/env python3
"""Insert proof annotations only into approved deterministic lowering output."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--isa',choices=['neon','rvv'],required=True);p.add_argument('--vlen',type=int,default=128);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
name='test_'+a.isa
s=a.lowered.read_text();s=s[s.index('void '+name+'('):];original=s
N=a.vlen//16
contract='''/*@ With (X Y : list fp32) @VF@
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
 cm_len(batch / 4, X, Y) && @VSL@
 FloatArray::full(input_a, batch / 2 + 3, X) *
 FloatArray::full(input_b, batch / 2 + 3, Y) *
 FloatArray::undef_full(output, batch / 4) *
 FloatArray::undef_full(output + batch / 4, batch / 4)
 @ENSURE@
'''.replace('@VF@','(vf : Z -> Z)' if a.isa=='rvv' else '').replace('@VSL@',f'vsl_ok({N}, vf) &&' if a.isa=='rvv' else '')
ENS_RVV='''Ensure FloatArray::full(input_a@pre, batch@pre / 2 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 2 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4, cm_piece(0, 0, batch@pre / 4, batch@pre / 4, X, Y)) *
 FloatArray::full(output@pre + batch@pre / 4, batch@pre / 4, cm_piece(1, 0, batch@pre / 4, batch@pre / 4, X, Y)) */'''
# NEON: the stored lists are only lane-wise nan_eqv (bit-identical, or both NaN) to the exact RVV lane values.
ENS_NEON='''Ensure exists (Lr : list fp32) (Li : list fp32),
 fp_eqv(Lr, cm_piece(0, 0, batch@pre / 4, batch@pre / 4, X, Y)) &&
 fp_eqv(Li, cm_piece(1, 0, batch@pre / 4, batch@pre / 4, X, Y)) &&
 FloatArray::full(input_a@pre, batch@pre / 2 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 2 + 3, Y) *
 FloatArray::full(output@pre, batch@pre / 4, Lr) *
 FloatArray::full(output@pre + batch@pre / 4, batch@pre / 4, Li) */'''
contract=contract.replace('@ENSURE@',ENS_NEON if a.isa=='neon' else ENS_RVV)
s=s[:s.index('{')]+contract+s[s.index('{'):]
if a.isa=='neon':
 inv='''/*@ Inv exists (k : Z) (Lr : list fp32) (Li : list fp32),
 k == batch@pre / 4 - batch / 4 && 0 <= batch && batch <= batch@pre && batch % 4 == 0 &&
 batch@pre > 0 && batch@pre % 4 == 0 &&
 ar == input_a@pre + k && ai == input_a@pre + batch@pre / 4 + k &&
 br == input_b@pre + k && bi == input_b@pre + batch@pre / 4 + k &&
 or == output@pre + k && oi == output@pre + batch@pre / 4 + k &&
 cm_len(batch@pre / 4, X, Y) &&
 fp_eqv(Lr, cm_piece(0, 0, k, batch@pre / 4, X, Y)) &&
 fp_eqv(Li, cm_piece(1, 0, k, batch@pre / 4, X, Y)) &&
 FloatArray::full(input_a@pre, batch@pre / 2 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 2 + 3, Y) *
 FloatArray::full(output@pre, k, Lr) *
 FloatArray::undef_full(or, batch / 4) *
 FloatArray::full(output@pre + batch@pre / 4, k, Li) *
 FloatArray::undef_full(oi, batch / 4) */
'''
 anchor='  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {'
 assert s.count(anchor)==1;s=s.replace(anchor,inv+anchor)
 for reg,ptr,base,ls,offset in [('var','ar','input_a','X',''),('vai','ai','input_a','X','batch@pre / 4 + '),('vbr','br','input_b','Y',''),('vbi','bi','input_b','Y','batch@pre / 4 + ')]:
  needle=f'qcpo_vld1q_f32(&{reg}, {ptr});';assert s.count(needle)==2
  s=s.replace(needle,needle[:-1]+f' /*@ where base = {base}@pre, n = batch@pre / 2 + 3, idx = {offset}batch@pre / 4 - batch / 4, S = some_all({ls}) */;')
 header='#include "'+str(a.lib.resolve()/'neon/neon_contracts.h')+'"\n'
 extra='/*@ include strategies "neon_array.strategies" */\nvoid qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;\n'
else:
 inv='''/*@ Inv exists (Ta Ti Tb Tu : list Z),
 0 < vl && vl <= @N@ && vl <= i && i <= n && n == batch@pre / 4 &&
 batch == batch@pre && batch > 0 && batch % 4 == 0 &&
 ar == input_a@pre && ai == input_a@pre + batch@pre / 4 &&
 br == input_b@pre && bi == input_b@pre + batch@pre / 4 &&
 out_r == output@pre && out_i == output@pre + batch@pre / 4 &&
 vsl_ok(@N@, vf) && cm_len(n, X, Y) &&
 Zlength(Ta) == @N@ - vl && Zlength(Ti) == @N@ - vl &&
 Zlength(Tb) == @N@ - vl && Zlength(Tu) == @N@ - vl &&
 FloatArray::full(input_a@pre, batch@pre / 2 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 2 + 3, Y) *
 FloatArray::full(out_r, i - vl, cm_piece(0, 0, i - vl, n, X, Y)) *
 FloatArray::undef_full(out_r + (i - vl), n - i + vl) *
 FloatArray::full(out_i, i - vl, cm_piece(1, 0, i - vl, n, X, Y)) *
 FloatArray::undef_full(out_i + (i - vl), n - i + vl) *
 UIntArray::full(var.s, @N@, app(rv_vle_f32_list(vl, sublist(i - vl, 2*n + 3, X)), Ta)) *
 UIntArray::full(vai.s, @N@, app(rv_vle_f32_list(vl, sublist(n + i - vl, 2*n + 3, X)), Ti)) *
 UIntArray::full(vbr.s, @N@, app(rv_vle_f32_list(vl, sublist(i - vl, 2*n + 3, Y)), Tb)) *
 UIntArray::full(vbi.s, @N@, app(rv_vle_f32_list(vl, sublist(n + i - vl, 2*n + 3, Y)), Tu)) */
'''.replace('@N@',str(N))
 assert s.count('  while (i < n) {')==1;s=s.replace('  while (i < n) {',inv+'  while (i < n) {')
 for arg in ['n','n - i']:
  needle=f'__riscv_vsetvl_e32m2({arg});';assert s.count(needle)==1
  s=s.replace(needle,needle[:-1]+' /*@ where vf = vf */;')
 for reg,ptr,base,ls in [('var','ar','input_a','X'),('vai','ai','input_a','X'),('vbr','br','input_b','Y'),('vbi','bi','input_b','Y')]:
  for suffix,arg,vl in [('','','vl'),('_next',' + i','next_vl')]:
   needle=f'qcp_p_vle32_v_f32m2(&{reg}{suffix}, {ptr}{arg}, {vl});';assert s.count(needle)==1
   s=s.replace(needle,needle[:-1]+f' /*@ where b = {base}@pre, n = batch@pre / 2 + 3, L = {ls} */;')
 layout='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvfloat32m2_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "vfloat32m2_t" ->ₛ "s") @N@.
'''.replace('@N@',str(N))
 (a.out/'layout').mkdir();(a.out/'layout/Layout.v').write_text(layout)
 header=(a.lib/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()
 extra=f'/*@ Import Coq Require Import C28Layout{a.vlen}.Layout */\n#define assert(c) qcp_assert(c)\n#define NULL ((void*)0)\n'
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(original)
prefix='''
typedef unsigned long long uintptr_t;
/*@ Import Coq Require Import C28.Model */
/*@ Extern Coq (cm_piece : Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list fp32)
 (cm_len : Z -> list fp32 -> list fp32 -> Prop)
 (fp_eqv : list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c28_array.strategies" */
struct xnn_f32_default_params { char unused; };
'''
(a.out/'kernel.c').write_text(header+extra+prefix+s)
(a.out/'contract.txt').write_text(contract)
