#!/usr/bin/env python3
"""Insert proof comments only into frozen rule-tool output."""
import argparse,re
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--lib',type=Path,required=True);ap.add_argument('--lowered',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--vlen',type=int,required=True);a=ap.parse_args()
n=a.vlen;a.out.mkdir(parents=True,exist_ok=False)
src=a.lowered.read_text();fn=src[src.index('void test_rvv('):];original=fn
param='store(&(params->scalar.min), int, lo) * store(&(params->scalar.max), int, hi)'
contract='''/*@ With (L : list Z) (lo : Z) (hi : Z) (vf : Z -> Z)
Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
 -128 <= lo && lo <= hi && hi <= 127 && vsl_ok(@N@, vf) &&
 CharArray::full(input, batch + 7, L) * CharArray::undef_full(output, batch) * @PARAM@
Ensure CharArray::full(input@pre, batch@pre + 7, L) *
 CharArray::full(output@pre, batch@pre, c29_out(lo, hi, batch@pre, L)) *
 store(&(params@pre->scalar.min), int, lo) * store(&(params@pre->scalar.max), int, hi) */
'''.replace('@N@',str(n)).replace('@PARAM@',param)
i=fn.index('{');fn=fn[:i]+contract+fn[i:]
inv='''/*@ Inv Assert exists (k : Z) (T : list Z),
 0 <= k && k < batch && batch == batch@pre && input == input@pre && output == output@pre && params == params@pre &&
 batch <= 9223372036854775807 && input != 0 && output != 0 &&
 -128 <= lo && lo <= hi && hi <= 127 && min_val == lo && max_val == hi &&
 vsl_ok(@N@, vf) && 0 < vl && vl <= @N@ && vl <= batch - k &&
 in_ptr == input + k && out_ptr == output + k && end_ptr == input + batch &&
 Zlength(T) == @N@ - vl &&
 CharArray::full(input, batch + 7, L) * CharArray::full(output, k, c29_out(lo, hi, k, L)) *
 CharArray::undef_full(out_ptr, batch - k) * @PARAM@ *
 UCharArray::full(vacc.s, @N@, app(rv_vle_s8_list(vl, sublist(k, batch + 7, L)), T)) */
'''.replace('@N@',str(n)).replace('@PARAM@',param)
fn=fn.replace('  while (in_ptr + vl < end_ptr) {',inv+'  while (in_ptr + vl < end_ptr) {')
for expr in ['(size_t)(end_ptr - in_ptr)','(size_t)(end_ptr - next_in_ptr)']:
 fn=fn.replace('__riscv_vsetvl_e8m8('+expr+');','__riscv_vsetvl_e8m8('+expr+') /*@ where vf = vf */;')
for ptr in ['in_ptr','next_in_ptr']:
 needle='qcp_p_vle8_v_i8m8(&'+('vacc' if ptr=='in_ptr' else 'vacc_next')+', '+ptr+', '+('vl' if ptr=='in_ptr' else 'next_vl')+');'
 fn=fn.replace(needle,needle[:-1]+' /*@ where b = input@pre, n = batch@pre + 7, L = L */;')
tokens=lambda s:re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
assert tokens(fn)==tokens(original)
header=(a.lib/f'rvv/rvv_contracts_vlen{n}.h').read_text()
structs='struct xnn_scalar_s8_minmax_params { int min; int max; };\nstruct xnn_s8_minmax_params { struct xnn_scalar_s8_minmax_params scalar; };\n'
extra='''
/*@ Import Coq Require Import C29.ClampSpec */
/*@ Import Coq Require Import C29Layout@N@.Layout */
/*@ include strategies "c29_array.strategies" */
/*@ Extern Coq (c29_out : Z -> Z -> Z -> list Z -> list Z) */
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''.replace('@N@',str(n))
(a.out/'kernel.c').write_text(header+extra+structs+fn)
(a.out/'contract.txt').write_text(contract)
(a.out/'layout').mkdir()
(a.out/'layout/Layout.v').write_text('''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvint8m8_t (p : Z) : Assertion :=
 UCharArray.undef_full &(p # "vint8m8_t" ->ₛ "s") @N@.
'''.replace('@N@',str(n)))
print('RVV',n,'annotation token identity passed')
