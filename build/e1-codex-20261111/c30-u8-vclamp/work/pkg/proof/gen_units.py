#!/usr/bin/env python3
"""Annotate unchanged tool output for defined input plus readable, possibly uninitialized padding."""
import argparse, pathlib, re, json
p=argparse.ArgumentParser()
p.add_argument('--library',type=pathlib.Path,required=True)
p.add_argument('--neon',type=pathlib.Path,required=True)
p.add_argument('--rvv',type=pathlib.Path,required=True)
p.add_argument('--out',type=pathlib.Path,required=True)
a=p.parse_args(); a.out.mkdir(parents=True,exist_ok=False)
def tokens(s): return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
params='store(&(params->scalar.min), unsigned int, lo) * store(&(params->scalar.max), unsigned int, hi)'
common='c30_bytes(L) && Zlength(L) == batch@pre && 0 < batch@pre && params == params@pre && 0 <= lo && lo <= hi && hi <= 255'
mem='UCharArray::full(input@pre, batch@pre, L) * UCharArray::undef_full(pointer_offset(input@pre, batch@pre, unsigned char), 7)'
contract='''/*@ With (L : list Z) (lo : Z) (hi : Z) @VF@
 Require 0 < batch && batch % sizeof(uint8_t) == 0 && input != 0 && output != 0 &&
  0 <= lo && lo <= hi && hi <= 255 && c30_bytes(L) && Zlength(L) == batch @VSL@ &&
  UCharArray::full(input, batch, L) * UCharArray::undef_full(pointer_offset(input, batch, unsigned char), 7) * UCharArray::undef_full(output, batch) * @PARAMS@
 Ensure UCharArray::full(input@pre, batch@pre, L) * UCharArray::undef_full(pointer_offset(input@pre, batch@pre, unsigned char), 7) *
  UCharArray::full(output@pre, batch@pre, c30_prefix(lo, hi, batch@pre, L)) *
  store(&(params@pre->scalar.min), unsigned int, lo) * store(&(params@pre->scalar.max), unsigned int, hi) */
'''
extra='''
/*@ Import Coq Require Import C30.Spec */
/*@ include strategies "c30_array.strategies" */
/*@ Extern Coq (c30_prefix : Z -> Z -> Z -> list Z -> list Z) (c30_bytes : list Z -> Prop) */
struct xnn_u8_minmax_params { struct { unsigned int min; unsigned int max; } scalar; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
'''
result={}
for isa in ['neon','rvv128','rvv256','rvv512']:
 d=a.out/isa; d.mkdir()
 src=(a.neon if isa=='neon' else a.rvv).read_text()
 name='test_neon' if isa=='neon' else 'test_rvv'
 original=src[src.index('void '+name+'('):]
 fn=original
 n=int(isa[3:]) if isa!='neon' else None
 con=contract.replace('@PARAMS@',params).replace('@VF@','' if n is None else '(vf : Z -> Z)').replace('@VSL@','' if n is None else f'&& vsl_ok({n}, vf)')
 i=fn.index('{'); fn=fn[:i]+con+fn[i:]
 if isa=='neon':
  vout='UCharArray::full(voutput_min.s, 16, n_vdupq_n_u8(lo)) * UCharArray::full(voutput_max.s, 16, n_vdupq_n_u8(hi))'
  inv='/*@ Inv Assert exists k, k == batch@pre - batch && '+common+' && 0 <= k && k <= batch@pre && batch == batch@pre - k && input == input@pre + k && output == output@pre + k && '+mem+' * UCharArray::full(output@pre, k, c30_prefix(lo, hi, k, L)) * UCharArray::undef_full(output, batch) * '+params+' * '+vout+' */\n'
  for b in [64,8]:
   at=f'  for (; batch >= {b}; batch -= {b}) {{'
   assert at in fn; fn=fn.replace(at,inv+at)
  for call in ['qcpo_vld1q_u8(&vacc0, input)','qcpo_vld1q_u8(&vacc1, input)','qcpo_vld1q_u8(&vacc2, input)','qcpo_vld1q_u8(&vacc3, input)']:
   fn=fn.replace(call+';',call+' /*@ where base = input@pre, n = batch@pre, idx = input - input@pre, L = L */;')
  call='qcpo_vld1_u8(&vacc, input)'
  fn=fn.replace(call+';',call+' /*@ where base = input@pre, n = batch@pre + 7, idx = input - input@pre, S = u8_some_pre(L,7) */;')
  (d/'vld1_u8_mixed_alias.h').write_bytes((a.library/'neon/vld1_u8_mixed_alias.h').read_bytes())
  header=(a.library/'neon/neon_contracts.h').read_text()
  header+='\n/*@ include strategies "u8_mixed.strategies" */\n#include "vld1_u8_mixed_alias.h"\n'
  (d/'neon_types.h').write_bytes((a.library/'neon/neon_types.h').read_bytes())
 else:
  inv=f'''/*@ Inv exists k (V : list Z), k == batch@pre - vl - batch && {common} && vsl_ok({n}, vf) &&
   0 <= k && 0 <= batch && 1 <= vl && vl <= {n} && k + vl + batch == batch@pre &&
   voutput_min == lo && voutput_max == hi && sublist(0, vl, V) == sublist(k, k + vl, L) &&
   in_ptr == input@pre + k + vl && out_ptr == output@pre + k &&
   {mem} * {params} *
   UCharArray::full(vdata.s, {n}, V) *
   UCharArray::full(output@pre, k, c30_prefix(lo, hi, k, L)) *
   UCharArray::undef_full(out_ptr, batch@pre - k) */\n'''
  at='  while (batch > 0) {'; assert at in fn; fn=fn.replace(at,inv+at)
  fn=re.sub(r'(__riscv_vsetvl_e8m8\(batch\))',r'\1 /*@ where vf = vf */',fn)
  for var,vl in [('vdata','vl'),('vnext','next_vl')]:
   call=f'qcp_p_vle8_v_u8m8(&{var}, in_ptr, {vl})'
   assert call in fn; fn=fn.replace(call+';',call+' /*@ where b = input@pre, n = batch@pre, L = L */;')
  header=(a.library/f'rvv/rvv_contracts_vlen{n}.h').read_text()
 assert tokens(fn)==tokens(original)
 layout=['From Coq Require Import ZArith String.', 'From SimpleC.SL Require Import Mem SeparationLogic.', 'Import Snaive_C_Rules64.', 'Local Open Scope string_scope.', 'Local Open Scope sac.']
 for typ,arr,count in ([('uint8x16_t','UCharArray',16),('uint8x8_t','UCharArray',8),('uint16x4_t','UShortArray',4),('uint32x2_t','UIntArray',2)] if n is None else [('vuint8m8_t','UCharArray',n)]):
  layout.append(f'Definition UndefStructPred{typ} (p : Z) : Assertion := {arr}.undef_full &(p # "{typ}" ->ₛ "s") {count}.')
 (d/'layout').mkdir()
 (d/'layout/Layout.v').write_text('\n'.join(layout)+'\n')
 (d/'kernel.c').write_text(header+extra+'\n/*@ Import Coq Require Import C30Layout'+isa+'.Layout */\n'+fn)
 (d/'contract.txt').write_text(con)
 result[isa]={'body_tokens_equal':True}
(a.out/'generation.json').write_text(json.dumps(result,indent=2)+'\n')
