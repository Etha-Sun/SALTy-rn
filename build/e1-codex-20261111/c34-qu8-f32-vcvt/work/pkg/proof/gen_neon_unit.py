#!/usr/bin/env python3
"""Add only proof comments to NEON output from the pinned lowering tool."""
from paths import PKG,LIB
from pathlib import Path
import sys,re
lower,out=map(Path,sys.argv[1:3]);out.mkdir(parents=True,exist_ok=True)
s=lower.read_text();body=s[s.index('void test_neon('):]
contract='''/*@ With (X : list Z) (zp : Z) (sc : fp32)
 Require sizeof(uint8_t) == 1 && batch % sizeof(uint8_t) == 0 && 0 < batch && batch <= 4611686018427387903 &&
 input != 0 && output != 0 && params != 0 && Zlength(X) == batch + 7 && 0 <= zp && zp <= 255 &&
 UCharArray::full(input, batch + 7, X) * FloatArray::undef_full(output, batch) *
 store(&(params->scalar.zero_point), int, zp) * store(&(params->scalar.scale), float, sc)
 Ensure exists Y, cvt_neon_rel(batch@pre, X, zp, sc, Y) &&
 UCharArray::full(input@pre, batch@pre + 7, X) * FloatArray::full(output@pre, batch@pre, Y) *
 store(&(params@pre->scalar.zero_point), int, zp) * store(&(params@pre->scalar.scale), float, sc) */
'''
i=body.index('{');body=body[:i]+contract+body[i:]
inv='''/*@ Inv exists k Y,
 sizeof(uint8_t) == 1 && batch % sizeof(uint8_t) == 0 && k == batch@pre - batch && 0 <= batch && batch <= batch@pre &&
 input == input@pre + k && output == output@pre + k && params == params@pre &&
 Zlength(X) == batch@pre + 7 && cvt_neon_rel(k, X, zp, sc, Y) &&
 UCharArray::full(input@pre, batch@pre + 7, X) *
 FloatArray::full(output@pre, k, Y) * FloatArray::undef_full(output, batch) *
 UShortArray::full(vminus_zero_point.s, 8, n_vdupq_n_s16(-zp)) *
 UIntArray::full(vscale.s, 4, n_vdupq_n_f32(sc)) *
 store(&(params->scalar.zero_point), int, zp) * store(&(params->scalar.scale), float, sc) */
'''
anchor='  for (; batch >= 8 * sizeof(uint8_t); batch -= 8 * sizeof(uint8_t)) {'
assert anchor in body;body=body.replace(anchor,inv+anchor)
needle='qcpo_vld1_u8(&vx, input);'
assert body.count(needle)==2
body=body.replace(needle,needle[:-1]+' /*@ where base = input@pre, n = batch@pre + 7, idx = batch@pre - batch, L = X */;')
cases=' || '.join('(batch == %d && (batch & (4 * sizeof(uint8_t))) == %d && (batch & (2 * sizeof(uint8_t))) == %d && (batch & (1 * sizeof(uint8_t))) == %d)' % (b,b&4,b&2,b&1) for b in range(1,8))
tail=inv.replace('/*@ Inv exists k Y,','/*@ Assert exists k Y,').replace('k == batch@pre - batch &&','1 <= batch && batch <= 7 && ('+cases+') && k == batch@pre - batch &&')
body=body.replace('    qcp_assert(batch >= 1 * sizeof(uint8_t));', tail+'    qcp_assert(batch >= 1 * sizeof(uint8_t));')

def tokens(s):
 s=re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
 return re.findall(r'\w+|[^\s\w]',s)
assert tokens(body)==tokens(s[s.index('void test_neon('):])
header='''#include "@LIB@/neon/neon_contracts.h"
/*@ Import Coq Require Import C34.NeonLane C34NeonLayout.Layout */
/*@ Extern Coq (cvt_neon_rel : Z -> list Z -> Z -> fp32 -> list fp32 -> Prop) */
/*@ include strategies "c34_array.strategies" */
#define XNN_UNLIKELY(x) (x)
struct xnn_qu8_f32_cvt_params { struct { int zero_point; float scale; } scalar; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''.replace('@LIB@',str(LIB))
(out/'kernel.c').write_text(header+body)
(out/'contract.txt').write_text(contract)
lay=['From Coq Require Import ZArith String.','From SimpleC.SL Require Import Mem SeparationLogic.','Import Snaive_C_Rules64.','Local Open Scope string_scope.','Local Open Scope sac.']
for typ,arr,n in [('uint8x8_t','UCharArray',8),('uint16x8_t','UShortArray',8),('int16x8_t','UShortArray',8),('int16x4_t','UShortArray',4),('int32x4_t','UIntArray',4),('float32x4_t','UIntArray',4),('float32x2_t','UIntArray',2)]:
 lay.append(f'Definition UndefStructPred{typ} (p : Z) : Assertion := {arr}.undef_full &(p # "{typ}" ->ₛ "s") {n}.')
(out/'layout').mkdir(exist_ok=True);(out/'layout/Layout.v').write_text('\n'.join(lay)+'\n')
