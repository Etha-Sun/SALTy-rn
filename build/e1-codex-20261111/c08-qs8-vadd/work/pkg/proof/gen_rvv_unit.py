#!/usr/bin/env python3
"""Add precise specification/invariant comments to the approved tool output."""
import argparse
from pathlib import Path
import re

PKG=Path(__file__).resolve().parents[1]
ROOT=Path('/srv/home/yuechunsun/tools/lean')
LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6'
FIELDS=[('a_zero_point','char','azp'),('b_zero_point','char','bzp'),('bias','int','bias'),
        ('a_multiplier','int','am'),('b_multiplier','int','bm'),('shift','int','sh'),
        ('output_zero_point','short','ozp'),('output_min','char','omin'),('output_max','char','omax')]
PARAMS=' * '.join(f'store(&(params->scalar.{f}), {t}, {v})' for f,t,v in FIELDS)
RANGES=' && '.join(['-128 <= azp','azp <= 127','-128 <= bzp','bzp <= 127',
  '-2097152 <= am','am <= 2097152','-2097152 <= bm','bm <= 2097152',
  '12 <= sh','sh <= 30','-32768 <= ozp','ozp <= 32767','-128 <= omin','omin <= 127',
  '-128 <= omax','omax <= 127','-2147483648 <= bias','bias <= 2147483647'])
FORMALS=' '.join(f'({x} : Z)' for x in ['azp','bzp','bias','am','bm','sh','ozp','omin','omax'])
P='azp, bzp, am, bm, sh, ozp, omin, omax'

def tokens(s):
    return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*',' ',s,flags=re.S))

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--vlen',type=int,required=True,choices=(128,256,512))
    ap.add_argument('--lowered',type=Path,required=True)
    ap.add_argument('--out-dir',type=Path,required=True)
    a=ap.parse_args(); d=a.out_dir.resolve();d.mkdir(parents=True,exist_ok=True)
    n=a.vlen//4
    text=a.lowered.read_text(); fn=text[text.index('void test_rvv('):]
    req=(f'0 < batch && batch <= 18446744073709551608 && input_a != 0 && input_b != 0 && output != 0 && '
         f'Zlength(A) == batch+7 && Zlength(B) == batch+7 && vsl_ok({n}, vf) && {RANGES} && '
         f'CharArray::full(input_a, batch+7, A) * CharArray::full(input_b, batch+7, B) * '
         f'CharArray::undef_full(output, batch) * {PARAMS}')
    ens=(f'CharArray::full(input_a@pre, batch@pre+7, A) * CharArray::full(input_b@pre, batch@pre+7, B) * '
         f'CharArray::full(output@pre, batch@pre, qs8_list({P}, sublist(0,batch@pre,A), sublist(0,batch@pre,B))) * {PARAMS}')
    contract=f'/*@ With (A : list Z) (B : list Z) (vf : Z -> Z) {FORMALS}\n Require {req}\n Ensure {ens} */'
    at=fn.index('{'); fn=fn[:at]+contract+'\n'+fn[at:]
    pure=(f'0 <= k && k <= batch@pre && batch@pre <= 18446744073709551608 && '
          f'input_a == input_a@pre+k && input_b == input_b@pre+k && output == output@pre+k && params == params@pre && '
          f'Zlength(A) == batch@pre+7 && Zlength(B) == batch@pre+7 && vsl_ok({n},vf) && {RANGES} && '
          f'a_multiplier == am && b_multiplier == bm && a_zero_point == azp && b_zero_point == bzp && '
          f'shift == sh && output_zero_point == ozp && output_min == omin && output_max == omax && '
          f'acc_offset_64 == -azp*am-bzp*bm && acc_offset == -azp*am-bzp*bm && vlmax == {n}')
    mem=(f'CharArray::full(input_a@pre,batch@pre+7,A) * CharArray::full(input_b@pre,batch@pre+7,B) * '
         f'CharArray::full(output@pre,k,qs8_list({P},sublist(0,k,A),sublist(0,k,B))) * CharArray::undef_full(output,batch) * '
         f'{PARAMS} * UIntArray::full(vacc_base.s,{n},rv_vmv_v_x_u32_list({n},-azp*am-bzp*bm))')
    anchor='  for (size_t vl; batch > 0; batch -= vl) {'
    assert fn.count(anchor)==1
    inv=re.sub(r'\bk\b','(batch@pre-batch)',f'{pure} && {mem}')
    fn=fn.replace(anchor,f'  /*@ Inv {inv} */\n'+anchor)
    fn=fn.replace('__riscv_vsetvl_e8m2(batch);','__riscv_vsetvl_e8m2(batch) /*@ where vf = vf */;')
    for name,arr,logical in [('va','input_a','A'),('vb','input_b','B')]:
        call=f'qcp_p_vle8_v_i8m2(&{name}, {arr}, vl);'
        fn=fn.replace(call,call[:-1]+f' /*@ where b = {arr}@pre, n = batch@pre+7, L = {logical} */;')
    original=text[text.index('void test_rvv('):]
    assert tokens(fn)==tokens(original),'annotations changed C tokens'
    micro=(ROOT/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
    paramdef=re.search(r'struct xnn_qs8_add_minmax_params \{.*?\n\};',micro,re.S).group()
    header=(LIB/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()
    context=('\n#include "qs8_array_def.h"\n/*@ include strategies "qs8_array.strategies" */\n'
       'typedef long long int64_t; typedef short int16_t;\n'+paramdef+'\n'
       '#define NULL 0\n#define assert(c) qcp_assert(c)\n#define __RISCV_VXRM_RNU 0\n#define __RISCV_VXRM_RDN 2\n'
       '/*@ Import Coq Require Import C08.Qs8Spec */\n'
       f'/*@ Import Coq Require Import C08Rvv{a.vlen}.Model */\n'
       '/*@ Extern Coq (qs8_list : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z) */\n')
    (d/'unit.c').write_text(header+context+fn)
    (d/'qs8_array.strategies').write_text((PKG/'proof/qs8_array.strategies').read_text())
    (d/'qs8_array_def.h').write_text((PKG/'proof/qs8_array_def.h').read_text())
    (d/'contract.txt').write_text(contract+'\n')
    model=('From Coq Require Import ZArith String List.\n'
           'From SimpleC.SL Require Export Mem SeparationLogic.\n'
           'Import Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n')
    for ty,ar in [('vint32m8_t','UIntArray'),('vint16m4_t','UShortArray'),('vint8m2_t','UCharArray')]:
        model+=f'Definition UndefStructPred{ty} (p : Z) : Assertion := {ar}.undef_full &(p # "{ty}" ->ₛ "s") {n}.\n'
    (d/'Model.v').write_text(model)
    print(d/'unit.c')

if __name__=='__main__':
    main()
