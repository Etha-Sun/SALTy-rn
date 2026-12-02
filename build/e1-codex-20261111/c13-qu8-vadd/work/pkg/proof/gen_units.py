#!/usr/bin/env python3
"""Generate full C units: pinned library contracts + only annotations on rule output."""
import argparse
from pathlib import Path
import re

PKG=Path(__file__).resolve().parents[1]
REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6'
ap=argparse.ArgumentParser();ap.add_argument('--out-dir',type=Path,required=True)
ap.add_argument('--side',choices=['neon','rvv'],required=True);ap.add_argument('--vlen',type=int,default=128)
a=ap.parse_args();out=a.out_dir.resolve();out.mkdir(parents=True,exist_ok=True);N=a.vlen//4

params=(PKG/'proof/preprocess/neon/input.i').read_text()
start=params.index('struct xnn_qu8_add_minmax_params {');end=params.index('} scalar;',start)+len('} scalar;')
end=params.index('};',end)+2
params=params[start:end]
fields=[('a_zero_point','unsigned char','Az'),('b_zero_point','unsigned char','Bz'),('bias','int','Bias'),
        ('a_multiplier','int','Ma'),('b_multiplier','int','Mb'),('shift','int','Sh'),
        ('output_zero_point','short','Oz'),('output_min','unsigned char','Lo'),('output_max','unsigned char','Hi')]
stores=' * '.join(f'store(&(params->scalar.{f}), {t}, {v})' for f,t,v in fields)
withvars='(A:list Z) (B:list Z) (Az:Z) (Bz:Z) (Bias:Z) (Ma:Z) (Mb:Z) (Sh:Z) (Oz:Z) (Lo:Z) (Hi:Z) (vf:Z -> Z)'
bound='0<=Az && Az<=255 && 0<=Bz && Bz<=255 && -2097152<=Ma && Ma<=2097152 && -2097152<=Mb && Mb<=2097152 && 12<=Sh && Sh<=30 && 0<=Oz && Oz<=255 && 0<=Lo && Lo<=255 && 0<=Hi && Hi<=255'
val=lambda n:f'c13_values({n},Az,Bz,Ma,Mb,Sh,Oz,Lo,Hi,A,B)'
decl='''/*@ Import Coq Require Import C13.Quantized */
/*@ Extern Coq (c13_values: Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z)
               (c13_round:Z -> Z) (c13_bias:Z -> Z -> Z -> Z -> Z -> Z)
               (Zlength:{A} -> list A -> Z) (app:{A} -> list A -> list A -> list A) */
'''
contract=f'''/*@ With {withvars}
 Require 0<batch && batch<=18446744073709551608 && input_a!=0 && input_b!=0 && output!=0 && params!=0 &&
         {bound} && -2147483648<=Bias && Bias<=2147483647 && vsl_ok({N},vf) &&
         Zlength(A)==batch+7 && Zlength(B)==batch+7 &&
         UCharArray::full(input_a,batch+7,A) * UCharArray::full(input_b,batch+7,B) * UCharArray::undef_full(output,batch) * {stores}
 Ensure UCharArray::full(input_a@pre,batch@pre+7,A) * UCharArray::full(input_b@pre,batch@pre+7,B) *
        UCharArray::full(output@pre,batch@pre,{val('batch@pre')}) * {stores} */'''

pure=f'''0<=k && k==batch@pre-batch && 0<=batch && batch<=batch@pre && 0<batch@pre && batch@pre<=18446744073709551608 &&
 input_a==input_a@pre+k && input_b==input_b@pre+k && output==output@pre+k && params==params@pre &&
 {bound} && -2147483648<=Bias && Bias<=2147483647 && vsl_ok({N},vf) &&
 Zlength(A)==batch@pre+7 && Zlength(B)==batch@pre+7'''
memory=f'''UCharArray::full(input_a@pre,batch@pre+7,A) * UCharArray::full(input_b@pre,batch@pre+7,B) *
 UCharArray::full(output@pre,k,{val('k')}) * UCharArray::undef_full(output,batch) * {stores}'''

if a.side=='neon':
    src=(PKG/'proof/lowered/neon-preprocessed/input.normalized.c').read_text()
    src=src[src.index('void test_neon('):]
    constants=' * '.join(f'{arr}::full({name}.s,{n},{fun}({v}))' for arr,name,n,fun,v in [
        ('UCharArray','va_zero_point',8,'n_vdup_n_u8','Az'),('UCharArray','vb_zero_point',8,'n_vdup_n_u8','Bz'),
        ('UIntArray','va_multiplier',4,'n_vdupq_n_s32','Ma'),('UIntArray','vb_multiplier',4,'n_vdupq_n_s32','Mb'),
        ('UIntArray','vright_shift',4,'n_vdupq_n_s32','-Sh'),('UShortArray','voutput_zero_point',8,'n_vdupq_n_s16','Oz'),
        ('UCharArray','voutput_min',8,'n_vdup_n_u8','Lo'),('UCharArray','voutput_max',8,'n_vdup_n_u8','Hi')])
    decl+='/*@ Import Coq Require Import C13.MemoryFacts */\n/*@ Extern Coq (c13_bytes:list Z -> Prop) */\n'
    inv=f'/*@ Inv exists k, {pure} && k % 8==0 && c13_bytes(A) && c13_bytes(B) && {memory} * {constants} */\n'
    src=src.replace('  for (; batch >=',inv+'  for (; batch >=',1)
    for name,values in [('input_a','A'),('input_b','B')]:
        src=re.sub(r'(qcpo_vld1_u8\([^;]*, '+name+r'\))\s*;',
                   r'\1 /*@ where base='+name+'@pre, n=batch@pre+7, idx=batch@pre-batch, L='+values+' */;',src)
    # Library NEON header does not declare the RVV logical vsetvl predicate.
    decl+='/*@ Import Coq Require Import VektoRvv.RvvModel */\n/*@ Extern Coq (vsl_ok:Z -> (Z -> Z) -> Prop) */\n'
    header=f'#include "{LIB}/neon/neon_contracts.h"\n'
else:
    src=(PKG/'proof/lowered/rvv-fixed/qu8-vadd-minmax.Bopt_fixed-rvv.lowered.c').read_text()
    src=src[src.index('void test_rvv('):]
    # C preprocessing for assert and XNN marker only; no source token rewrite.
    scalar='a_zp==Az && b_zp==Bz && a_mult==Ma && b_mult==Mb && shift==Sh && out_zp==Oz && out_min==Lo && out_max==Hi && bias== -(Az*Ma+Bz*Mb)'
    reg=f'UIntArray::full(vfbias.s,{N},rv_vmv_v_x_u32_list({N},fused_bias))'
    inv=f'''/*@ Inv exists k, {pure} && {scalar} && rounding_const==c13_round(Sh) &&
        fused_bias==c13_bias(Az,Bz,Ma,Mb,Sh) && vlmax=={N} && {memory} * {reg} */\n'''
    # Negative-shift loops are unreachable in the proved init domain. QCP still
    # parses their original, unmodified C text; no removal or manual rewriting.
    src=src.replace('      while (batch > 0) {',inv+'      while (batch > 0) {',2)
    src=src.replace('__riscv_vsetvl_e8m2(batch);','__riscv_vsetvl_e8m2(batch) /*@ where vf=vf */;')
    for name,values in [('input_a','A'),('input_b','B')]:
        src=re.sub(r'(qcp_p_vle8_v_u8m2\([^;]*, '+name+r', vl\))\s*;',
                   r'\1 /*@ where b='+name+'@pre, n=batch@pre+7, L='+values+' */;',src)
    header=f'#include "{LIB}/rvv/rvv_contracts_vlen{a.vlen}.h"\n'

idx=src.index('{');src=src[:idx]+contract+'\n'+src[idx:]
prefix='#define assert(x) ((void)0)\n#define NULL ((void*)0)\n#define XNN_OOB_READS\n'
if a.side=='rvv': prefix+='typedef short int16_t;\n#define __RISCV_VXRM_RDN 2\n'
unit=prefix+header+'\n'+params+'\n'+decl+'\n/*@ include strategies "c13.strategies" */\n'+src
(out/'kernel.in.c').write_text(unit)
# Only CPP expands the explicit macro configuration. The rule function itself
# remains unchanged except contracts, Inv and where comments.
import subprocess
subprocess.run(['gcc','-E','-P','-CC',str(out/'kernel.in.c'),'-o',str(out/'kernel.c')],check=True,timeout=60)
(out/'contract.txt').write_text(contract)

defs='/*@ Extern Coq (app:{A} -> list A -> list A -> list A) */\n'
(out/'c13_def.h').write_text(defs)
rules=['#include "c13_def.h"\n'];i=0
for array in ['UCharArray','UShortArray','UIntArray']:
 def rule(priority,body):
  global i
  i+=1;rules.append(f'id : {i}\npriority : {priority}\n{body}\n')
 if array=='UCharArray':
  for kind in ['full','undef_full']:
   suffix=', ?l' if kind=='full' else ''
   valarg=', l' if kind=='full' else ''
   rule('core(0)',f'''right : {array}::{kind}(pointer_offset(?p,?k,unsigned char), ?n{suffix}) at 0
check : infer(k==0);
action : right_erase(0); right_add({array}::{kind}(p,n{valarg}));''')
   for side in ['left','right']:
    rule('core(0)',f'''{side} : {array}::{kind}(pointer_offset(pointer_offset(?p,?j,unsigned char),?k,unsigned char), ?n{suffix}) at 0
action : {side}_erase(0); {side}_add({array}::{kind}(pointer_offset(p,j+k,unsigned char),n{valarg}));''')
 rule('core(0)',f'left : {array}::full(?p, ?n, ?l) at 0\nright : {array}::undef_full(?p, ?n) at 1\naction : left_erase(0); right_erase(1);')
 rule('core(1)',f'left : {array}::full(?p, ?n, ?l) at 0\nright : {array}::full(?p, ?m, ?r) at 1\ncheck : infer(n == m);\naction : left_erase(0); right_erase(1); right_add(l == r);')
 rule('core(1)',f'left : {array}::undef_full(?p, ?n) at 0\nright : {array}::undef_full(?q, ?m) at 1\ncheck : infer(n == m); infer(q==p);\naction : left_erase(0); right_erase(1);')
 for kind in ['full','undef_full']:
  args='?p, ?n, ?l' if kind=='full' else '?p, ?n'
  extra='right_add(l == nil{Z}); ' if kind=='full' else ''
  rule('core(1)',f'right : {array}::{kind}({args}) at 0\ncheck : infer(n == 0);\naction : {extra}right_erase(0);')
  rule('post(2)',f'left : {array}::{kind}({args}) at 0\ncheck : infer(n == 0);\naction : left_erase(0);')
 if array=='UCharArray':
  rule('core(2)',f'''left : {array}::undef_full(?p, ?n) at 0
right : {array}::undef_full(?q, ?m) at 1
check : infer(q==p); infer(0 <= m); infer(m <= n);
action : left_erase(0); left_add({array}::undef_full(p,m));
         left_add({array}::undef_full(pointer_offset(p,m,unsigned char),n-m));''')
  rule('core(2)',f'''left : {array}::full(?p, ?n1, ?l1) at 0
       {array}::full(?q, ?n2, ?l2) at 1
right : {array}::full(p, ?n, ?l) at 2
check : infer(0<=n1); infer(n1<=n); infer(q==pointer_offset(p,n1,unsigned char)); infer(n==n1+n2);
action : left_erase(0); left_erase(1); left_add({array}::full(p,n,app{{Z}}(l1,l2)));''')
(out/'c13.strategies').write_text('\n'.join(rules))
print(out/'kernel.c')
