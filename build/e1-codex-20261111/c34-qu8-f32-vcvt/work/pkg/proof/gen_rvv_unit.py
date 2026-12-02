#!/usr/bin/env python3
"""Add annotations to tool-generated C, with an executable token equality check."""
from paths import PKG,LIB
from pathlib import Path
import sys,re
v=int(sys.argv[1]);lower=Path(sys.argv[2]);out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
n=v//4
body=lower.read_text();body=body[body.index('void test_rvv('):]
contract='''/*@ With (X : list Z) (zp : Z) (sc : fp32) (vf : Z -> Z)
 Require 0 < batch && batch <= 4611686018427387903 &&
 input != 0 && output != 0 && params != 0 &&
 0 <= zp && zp <= 255 && Zlength(X) == batch + 7 && vsl0_ok(@N@, vf) &&
 UCharArray::full(input, batch + 7, X) * FloatArray::undef_full(output, batch) *
 store(&(params->scalar.zero_point), int, zp) * store(&(params->scalar.scale), float, sc)
 Ensure UCharArray::full(input@pre, batch@pre + 7, X) *
 FloatArray::full(output@pre, batch@pre, cvt_values(batch@pre, X, zp, sc)) *
 store(&(params@pre->scalar.zero_point), int, zp) * store(&(params@pre->scalar.scale), float, sc) */
'''.replace('@N@',str(n))
i=body.index('{');body=body[:i]+contract+body[i:]
inv='''/*@ Inv exists k,
 k == batch@pre - batch && 0 <= batch && batch <= batch@pre &&
 input == input@pre + k && output == output@pre + k * sizeof(float) &&
 params == params@pre && zero_point == zp && scale == sc && vlmax == @N@ &&
 vsl0_ok(@N@, vf) && Zlength(X) == batch@pre + 7 &&
 UCharArray::full(input@pre, batch@pre + 7, X) *
 FloatArray::full(output@pre, k, cvt_values(k, X, zp, sc)) *
 FloatArray::undef_full(output, batch) *
 store(&(params->scalar.zero_point), int, zp) * store(&(params->scalar.scale), float, sc) */
'''.replace('@N@',str(n))
body=body.replace('  while (batch >= 2 * vlmax) {',inv+'  while (batch >= 2 * vlmax) {')
body=body.replace('  while (batch > 0) {',inv+'  while (batch > 0) {')
body=body.replace('__riscv_vsetvl_e8m2(batch);','__riscv_vsetvl_e8m2(batch) /*@ where(avl0) vf = vf */;')
for args in ['&vx1, input, vlmax','&vx2, input + vlmax, vlmax','&vx, input, vl']:
 needle='qcp_p_vle8_v_u8m2('+args+')'
 assert body.count(needle+';')==1
 body=body.replace(needle+';',needle+' /*@ where b = input@pre, n = batch@pre + 7, L = X */;')
def tokens(s):
 s=re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
 return re.findall(r'\w+|[^\s\w]',s)
original=lower.read_text();original=original[original.index('void test_rvv('):]
assert tokens(original)==tokens(body)
header=(LIB/f'rvv/rvv_contracts_vlen{v}.h').read_text()
header+=(LIB/f'rvv/rvv_avl0_contracts_vlen{v}.h').read_text()
extra='''
/*@ Import Coq Require Import C34.Model C34Layout@V@.Layout */
/*@ Extern Coq (cvt_values : Z -> list Z -> Z -> fp32 -> list fp32) */
/*@ include strategies "c34_array.strategies" */
struct xnn_qu8_f32_cvt_params { struct { int zero_point; float scale; } scalar; };
#define XNN_OOB_READS
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''.replace('@V@',str(v))
(out/'kernel.c').write_text(header+extra+body)
(out/'contract.txt').write_text(contract)
lay=['From Coq Require Import ZArith String.','From SimpleC.SL Require Import Mem SeparationLogic.','Import Snaive_C_Rules64.','Local Open Scope string_scope.','Local Open Scope sac.']
for typ,arr in [('vuint8m2_t','UCharArray'),('vuint16m4_t','UShortArray'),('vint16m4_t','UShortArray'),('vfloat32m8_t','UIntArray')]:
 lay.append(f'Definition UndefStructPred{typ} (p : Z) : Assertion := {arr}.undef_full &(p # "{typ}" ->ₛ "s") {n}.')
(out/'layout').mkdir(exist_ok=True);(out/'layout/Layout.v').write_text('\n'.join(lay)+'\n')
