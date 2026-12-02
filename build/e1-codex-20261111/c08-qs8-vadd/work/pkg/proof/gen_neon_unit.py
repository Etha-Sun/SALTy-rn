#!/usr/bin/env python3
"""Add comments only to the tool-generated original A, using unified contracts."""
import argparse
from pathlib import Path
import re
from gen_rvv_unit import PARAMS,RANGES,FORMALS,P,tokens

PKG=Path(__file__).resolve().parents[1]
ROOT=Path('/srv/home/yuechunsun/tools/lean')
LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6'

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--lowered',type=Path,required=True)
    ap.add_argument('--out-dir',type=Path,required=True)
    a=ap.parse_args();d=a.out_dir.resolve();d.mkdir(parents=True,exist_ok=True)
    original=a.lowered.read_text();fn=original
    req=(f'0 < batch && batch % sizeof(int8_t) == 0 && batch <= 18446744073709551608 && input_a != 0 && input_b != 0 && output != 0 && '
         f'Zlength(A) == batch+7 && Zlength(B) == batch+7 && {RANGES} && '
         f'CharArray::full(input_a,batch+7,A) * CharArray::full(input_b,batch+7,B) * '
         f'CharArray::undef_full(output,batch) * {PARAMS}')
    ens=(f'CharArray::full(input_a@pre,batch@pre+7,A) * CharArray::full(input_b@pre,batch@pre+7,B) * '
         f'CharArray::full(output@pre,batch@pre,qs8_list({P},sublist(0,batch@pre,A),sublist(0,batch@pre,B))) * {PARAMS}')
    contract=f'/*@ With (A : list Z) (B : list Z) {FORMALS}\n Require {req}\n Ensure {ens} */'
    pos=fn.index('{');fn=fn[:pos]+contract+'\n'+fn[pos:]
    constants=[('va_zero_point','UCharArray',8,'n_vdup_n_s8(azp)'),
        ('vb_zero_point','UCharArray',8,'n_vdup_n_s8(bzp)'),
        ('va_multiplier','UIntArray',4,'n_vdupq_n_s32(am)'),
        ('vb_multiplier','UIntArray',4,'n_vdupq_n_s32(bm)'),
        ('vright_shift','UIntArray',4,'n_vdupq_n_s32(-sh)'),
        ('voutput_zero_point','UShortArray',8,'n_vdupq_n_s16(ozp)'),
        ('voutput_min','UCharArray',16,'n_vdupq_n_s8(omin)'),
        ('voutput_max','UCharArray',16,'n_vdupq_n_s8(omax)')]
    constmem=' * '.join(f'{ar}::full({v}.s,{n},{val})' for v,ar,n,val in constants)
    k='(batch@pre-batch)'
    pure=(f'0 <= batch && batch <= batch@pre && batch@pre <= 18446744073709551608 && '
          f'Zlength(A)==batch@pre+7 && Zlength(B)==batch@pre+7 && params==params@pre && {RANGES}')
    ptr=(f'input_a==input_a@pre+{k} && input_b==input_b@pre+{k} && output==output@pre+{k}')
    mem=(f'CharArray::full(input_a@pre,batch@pre+7,A) * CharArray::full(input_b@pre,batch@pre+7,B) * '
         f'CharArray::full(output@pre,{k},qs8_list({P},sublist(0,{k},A),sublist(0,{k},B))) * '
         f'CharArray::undef_full(output,batch) * {PARAMS} * {constmem}')
    anchor='  for (; batch >= 16 * sizeof(int8_t); batch -= 16 * sizeof(int8_t)) {'
    assert fn.count(anchor)==1
    fn=fn.replace(anchor,f'  /*@ Inv {pure} && {ptr} && {mem} */\n'+anchor)
    tailptr=(f'((batch > 0 && {ptr}) || (batch == 0 && input_a==input_a && input_b==input_b))')
    anchor='    } while (batch != 0);'
    assert fn.count(anchor)==1
    fn=fn.replace(anchor,f'    }} /*@ Inv Assert {pure} && {tailptr} && {mem} */\n    while (batch != 0);')
    tail=fn.index('  if (batch != 0) {');cnt={'input_a':0,'input_b':0}
    pattern=re.compile(r'qcpo_vld1_s8\(&(\w+), (input_[ab])\);')
    def load(m):
        arr=m.group(2);L='A' if arr=='input_a' else 'B'
        offset=8*cnt[arr] if m.start()<tail else 0
        if m.start()<tail:cnt[arr]+=1
        return m.group()[:-1]+f' /*@ where base={arr}@pre, n=batch@pre+7, idx=batch@pre-batch+{offset}, L={L} */;'
    fn=pattern.sub(load,fn)
    # Tail branch refinement: retain every live register resource, weakening
    # intermediate values to undefined but preserving vout's exact model.
    anchor='      } else {\n        if (batch & (4 * sizeof(int8_t))) {'
    assert fn.count(anchor)==1
    at=fn.index(anchor)
    scopes=[[]]
    for line in fn[:at].splitlines():
        for ch in re.sub(r'/\*.*?\*/','',line):
            if ch=='{':scopes.append([])
            elif ch=='}':scopes.pop()
        decl=re.fullmatch(r'\s*((?:u?int)\d+x\d+_t) (\w+);',line)
        if decl:scopes[-1].append((decl.group(1),decl.group(2)))
    live=[(t,v) for scope in scopes for t,v in scope if v not in {x[0] for x in constants}]
    temps=[]
    for t,v in live:
        if v=='vout01234567':continue
        width,lanes=map(int,re.search(r'(\d+)x(\d+)_t',t).groups())
        arr={8:'UCharArray',16:'UShortArray',32:'UIntArray'}[width]
        temps.append(f'{arr}::undef_full({v}.s,{lanes})')
    bcases=[]
    for b in range(1,8):
        bcases.append(f'(batch=={b} && (batch&4)=={b&4} && (batch&2)=={b&2} && (batch&1)=={b&1})')
    out8=f'UCharArray::full(vout01234567.s,8,qs8_neon_block8({P},win_get({k},8,A),win_get({k},8,B)))'
    tailpure=f'{pure} && 1<=batch && batch<=7 && ('+' || '.join(bcases)+') && '
    tailpure+=f'input_a==input_a@pre+{k}+8 && input_b==input_b@pre+{k}+8 && output==output@pre+{k}'
    assertion='/*@ Assert '+tailpure+' && '+mem+' * '+out8+' * '+' * '.join(temps)+' */'
    fn=fn.replace(anchor,'      } else {\n        '+assertion+'\n        if (batch & (4 * sizeof(int8_t))) {')
    fn=fn.replace('qcpo_vst1_lane_u32((void*) output, &qcpv_h38, 0);',
        'qcpo_vst1_lane_u32((void*) output, &qcpv_h38, 0) /*@ where m=4 */;')
    fn=fn.replace('qcpo_vst1_lane_u16((void*) output, &qcpv_h39, 0);',
        'qcpo_vst1_lane_u16((void*) output, &qcpv_h39, 0) /*@ where m=2 */;')
    assert tokens(fn)==tokens(original),'kernel tokens changed'
    micro=(ROOT/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
    params=re.search(r'struct xnn_qs8_add_minmax_params \{.*?\n\};',micro,re.S).group()
    ctx=('\n'+params+'\n#include "qs8_array_def.h"\n/*@ include strategies "qs8_array.strategies" */\n'
         '/*@ Import Coq Require Import C08.Qs8Spec */\n'
         '/*@ Import Coq Require Import C08.Qs8Neon */\n'
         '/*@ Import Coq Require Import C08Neon.Model */\n'
         '/*@ Extern Coq (qs8_list : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z) */\n'
         '/*@ Extern Coq (qs8_neon_block8 : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z) */\n'
         'void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;\n')
    (d/'unit.c').write_text((LIB/'neon/neon_contracts.h').read_text()+ctx+fn)
    (d/'neon_types.h').write_bytes((LIB/'neon/neon_types.h').read_bytes())
    for f in ('qs8_array.strategies','qs8_array_def.h'):(d/f).write_bytes((PKG/'proof'/f).read_bytes())
    (d/'contract.txt').write_text(contract+'\n')
    model=('From Coq Require Import ZArith String List.\n'
           'From SimpleC.SL Require Export Mem SeparationLogic.\nImport Snaive_C_Rules64.\n'
           'Local Open Scope string_scope.\nLocal Open Scope sac.\n')
    for ty,ar,n in [('int8x8_t','UCharArray',8),('int8x16_t','UCharArray',16),
            ('int16x4_t','UShortArray',4),('int16x8_t','UShortArray',8),('int32x4_t','UIntArray',4),
            ('uint16x4_t','UShortArray',4),('uint32x2_t','UIntArray',2)]:
        model+=f'Definition UndefStructPred{ty} (p : Z) : Assertion := {ar}.undef_full &(p # "{ty}" ->ₛ "s") {n}.\n'
    (d/'Model.v').write_text(model)
    print(d/'unit.c')

if __name__=='__main__':main()
