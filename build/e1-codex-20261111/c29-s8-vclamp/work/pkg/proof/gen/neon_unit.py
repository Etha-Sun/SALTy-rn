#!/usr/bin/env python3
"""Annotate tool output; library aliases select the signed-byte store view."""
from pathlib import Path
import argparse,re
ap=argparse.ArgumentParser();ap.add_argument('--lib',required=True,type=Path);ap.add_argument('--lowered',required=True,type=Path);ap.add_argument('--out',required=True,type=Path);a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=False)
fn=a.lowered.read_text();fn=fn[fn.index('void test_neon('):];original=fn
param='store(&(params->scalar.min), int, lo) * store(&(params->scalar.max), int, hi)'
contract='''/*@ With (L : list Z) (lo : Z) (hi : Z)
Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
 -128 <= lo && lo <= hi && hi <= 127 &&
 CharArray::full(input, batch + 7, L) * CharArray::undef_full(output, batch) * @PARAM@
Ensure CharArray::full(input@pre, batch@pre + 7, L) *
 CharArray::full(output@pre, batch@pre, c29_out(lo, hi, batch@pre, L)) *
 store(&(params@pre->scalar.min), int, lo) * store(&(params@pre->scalar.max), int, hi) */
'''.replace('@PARAM@',param)
i=fn.index('{');fn=fn[:i]+contract+fn[i:]
initial="""/*@ Assert 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
 batch == batch@pre && input == input@pre && output == output@pre && params == params@pre &&
 batch % sizeof(int8_t) == 0 && -128 <= lo && lo <= hi && hi <= 127 &&
 CharArray::full(input, batch + 7, L) * CharArray::undef_full(output, batch) * @PARAM@ */
""".replace('@PARAM@',param)
fn=fn.replace('  qcp_assert(batch % sizeof(int8_t) == 0);',initial+'  qcp_assert(batch % sizeof(int8_t) == 0);')

inv='''/*@ Inv Assert exists (k : Z),
 k == batch@pre - batch && 0 <= batch && batch <= batch@pre &&
 batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && params == params@pre &&
 -128 <= lo && lo <= hi && hi <= 127 &&
 input == input@pre + k && output == output@pre + k &&
 CharArray::full(input@pre, batch@pre + 7, L) *
 CharArray::full(output@pre, k, c29_out(lo, hi, k, L)) *
 CharArray::undef_full(output, batch) * @PARAM@ *
 UCharArray::full(voutput_max.s, 16, n_vdupq_n_s8(hi)) *
 UCharArray::full(voutput_min.s, 16, n_vdupq_n_s8(lo)) */
'''.replace('@PARAM@',param)
for stride in [64,8]:
 anchor=f'  for (; batch >= {stride}; batch -= {stride}) {{';assert fn.count(anchor)==1;fn=fn.replace(anchor,inv+anchor)
for name in ['qcpo_vld1q_s8','qcpo_vld1_s8']:
 fn=re.sub(r'('+name+r'\([^;]+\));',r'\1 /*@ where base = input@pre, n = batch@pre + 7, idx = input - input@pre, L = L */;',fn)
for j in range(4):
 needle=f'qcpo_vst1q_s8(output, &vacc{j});'
 fn=fn.replace(needle,needle[:-1]+f' /*@ where m = batch - {16*j} */;')
fn=fn.replace('qcpo_vst1_s8(output, &vacc);','qcpo_vst1_s8(output, &vacc) /*@ where m = batch */;')
fn=fn.replace('qcpo_vst1_lane_s8(output, &vacc, 0);','qcpo_vst1_lane_s8(output, &vacc, 0) /*@ where m = 1 */;')
tokens=lambda s:re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
assert tokens(fn)==tokens(original)
extra='''
/*@ Import Coq Require Import C29.ClampSpec */
/*@ Import Coq Require Import C29NeonLayout.Layout */
/*@ include strategies "c29_array.strategies" */
/*@ Extern Coq (c29_out : Z -> Z -> Z -> list Z -> list Z) */
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
struct xnn_s8_minmax_params { struct { int min; int max; } scalar; };
#define qcpo_vst1_lane_u32 qcpo_vst1_lane_u32_sb
#define qcpo_vst1_lane_u16 qcpo_vst1_lane_u16_sb
'''
# The complete header and types are supplied without modifying their bytes.
(a.out/'kernel.c').write_text('#include "'+str(a.lib.resolve()/'neon/neon_contracts.h')+'"\n'+extra+fn)
(a.out/'contract.txt').write_text(contract)
(a.out/'layout').mkdir()
l='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
'''
for typ,arr,n in [('int8x16_t','UCharArray',16),('int8x8_t','UCharArray',8),('uint16x4_t','UShortArray',4),('uint32x2_t','UIntArray',2)]:
 l+=f'Definition UndefStructPred{typ} (p : Z) : Assertion := {arr}.undef_full &(p # "{typ}" ->ₛ "s") {n}.\n'
(a.out/'layout/Layout.v').write_text(l)
print('NEON annotation token identity passed')
