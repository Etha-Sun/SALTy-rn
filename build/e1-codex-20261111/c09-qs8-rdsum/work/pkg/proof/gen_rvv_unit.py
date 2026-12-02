#!/usr/bin/env python3
"""Insert only proof annotations into the approved lowering's function body."""
import argparse,re
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--out-dir',required=True);a.add_argument('--lowered',required=True);args=a.parse_args();V=args.vlen;assert V in (128,256,512);N=V//4
D=Path(args.out_dir).resolve();D.mkdir(parents=True,exist_ok=True)
source=Path(args.lowered).read_text();fn=source[source.index('void test_rvv('):];pos=fn.index('{');sig,body=fn[:pos].rstrip(),fn[pos:]
extern='''/*@ Import Coq Require Import Qs8Rdsum.RvvState */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem:RDMap -> Assertion) (rd_read:RDMap -> Z -> Z -> list Z)
 (rd_rest:RDMap -> Z -> Z -> Assertion)
 (rd_window:RDMap -> Z -> Z -> Prop)
 (e1_inputs:RDMap -> Z -> Z -> Z -> Z -> Prop)
 (e1_zero:RDMap -> Z -> Z -> Z -> Prop)
 (e1_C005:Z -> list Z -> Prop)
 (e1_results:RDMap -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (e1_prefix:RDMap -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (e1_min240:Z -> Z)
 (e1_v16:RDMap -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
 (e1_v32:RDMap -> Z -> Z -> Z -> Z -> Z -> list Z) */
'''
common=['rows==rows@pre','0<rows@pre','rows@pre<=16777216','0<channels@pre','channels@pre<=4611686018427387903','0<=channels','channels<=channels@pre','input_stride==input_stride@pre','0<=input_stride','input_stride<=18446744073709551615','zero==zero@pre','params==params@pre','input@pre>0','output@pre>0','Zlength(Init)==channels@pre','e1_C005(rows@pre,Init)','e1_inputs(M,input@pre,rows@pre,channels@pre,input_stride@pre)','e1_zero(M,zero@pre,rows@pre,channels@pre)',f'vsl_ok({N},vf)']
k='(channels@pre-channels)';start='(rows@pre-r)';done='(batch_size-current_batch)'
common += [f'input==input@pre+{k}', f'output==output@pre+{k}*sizeof(int)']
heap=['rd_mem(M)',f'IntArray::full(output@pre,{k},e1_prefix(M,input@pre,rows@pre,input_stride@pre,{k},Init))',f'IntArray::full(output,channels,sublist({k},channels@pre,Init))']
wide=f'UIntArray::full(vacc.s,{N},app(e1_v32(M,input@pre,input_stride@pre,{k},{start},vl),TW))'
narrow=f'UShortArray::full(vacc16.s,{N},app(e1_v16(M,input@pre,input_stride@pre,{k},{start},{done},vl),TN))'
strip=['0<channels','0<vl',f'vl<={N}','vl<=channels']
row=common+strip+['0<=r','r<=rows@pre',f'Zlength(TW)=={N}-vl',f'((size_t)i_ptr-(size_t)input-{start}*input_stride)==0']
inner=common+strip+['0<r','r<=rows@pre','batch_size==e1_min240(r)','0<batch_size','batch_size<=240','batch_size<=r','0<=current_batch','current_batch<=batch_size',f'Zlength(TW)=={N}-vl',f'Zlength(TN)=={N}-vl',f'((size_t)i_ptr-(size_t)input-({start}+{done})*input_stride)==0']
def annotation(kind,pures,resources,exist=''):
 return '/*@ '+kind+' '+('exists '+exist+', ' if exist else '')+' && '.join('('+x+')' for x in pures)+' && '+' * '.join(resources)+' */\n'
contract=f'''/*@ With (M:RDMap) (Init:list Z) (vf:Z -> Z)
 Require 0<rows && rows<=18446744073709551615 && 0<channels && channels<=4611686018427387903 && 0<=input_stride && input_stride<=18446744073709551615 && input>0 && output>0 && e1_C005(rows,Init) && e1_inputs(M,input,rows,channels,input_stride) && e1_zero(M,zero,rows,channels) && Zlength(Init)==channels && vsl_ok({N},vf) && rd_mem(M) * IntArray::full(output,channels,Init)
 Ensure rd_mem(M) * IntArray::full(output@pre,channels@pre,e1_results(M,input@pre,rows@pre,channels@pre,input_stride@pre,Init)) */'''
anchors=[('  while (channels > 0) {',annotation('Inv',common,heap)),('    while (r > 0) {',annotation('Inv',row,heap+[wide],'(TW:list Z)')),('      while (current_batch >= 16) {',annotation('Inv',inner,heap+[wide,narrow],'(TW:list Z) (TN:list Z)')),('      while (current_batch > 0) {',annotation('Inv',inner+['current_batch<16'],heap+[wide,narrow],'(TW:list Z) (TN:list Z)'))]
for anchor,ann in anchors:
 assert body.count(anchor)==1,anchor;body=body.replace(anchor,ann+anchor)
# Each expanded row is cut back to the mathematical accumulator. Dead vector
# temporaries remain owned as undef arrays, so no C frame resource is discarded.
for step in range(1,17):
 anchor=f'qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t{step}); i_ptr += input_stride;'
 assert body.count(anchor)==1
 progress=f'({done}+{step})'
 ps=[x.replace(f'({start}+{done})',f'({start}+{progress})') for x in inner]+['16<=current_batch']
 if step<16:ps+=['rd_window(M,i_ptr,vl)']
 acc=f'UShortArray::full(vacc16.s,{N},app(e1_v16(M,input@pre,input_stride@pre,{k},{start},{progress},vl),TN))'
 temps=[f'UCharArray::undef_full(vin.s,{N})']+[f'UShortArray::undef_full(qcpv_t{j}.s,{N})' for j in range(1,step+1)]
 cut=annotation('Assert',ps,heap+[wide,acc]+temps,'(TW:list Z) (TN:list Z)')
 body=body.replace(anchor,anchor+'\n'+cut)
# A checked read-map strategy opens only windows established at this cut.
anchor='        vint8m2_t vin;'
assert body.count(anchor)==2
pos=body.index(anchor);facts=[]; addr='i_ptr'
for j in range(16):
 facts.append(f'rd_window(M,{addr},vl)');addr=f'({addr}+input_stride)'
ann=annotation('Assert',inner+['16<=current_batch']+facts,heap+[wide,narrow],'(TW:list Z) (TN:list Z)')
body=body[:pos]+ann+body[pos:];pos=body.index(anchor,body.index('while (current_batch > 0)'))
ann=annotation('Assert',inner+['0<current_batch','current_batch<16','rd_window(M,i_ptr,vl)'],heap+[wide,narrow],'(TW:list Z) (TN:list Z)')
body=body[:pos]+ann+body[pos:]
# Each borrow explicitly selects its window and immutable map values.
body=body.replace('__riscv_vsetvl_e8m2(channels);','__riscv_vsetvl_e8m2(channels) /*@ where vf=vf */;')
body=body.replace('qcp_p_vle8_v_i8m2(&vin, i_ptr, vl);','qcp_p_vle8_v_i8m2(&vin, i_ptr, vl) /*@ where b=i_ptr,n=vl,L=rd_read(M,i_ptr,vl) */;')
body=body.replace('qcp_p_vle32_v_i32m8(&vo, output, vl);',f'qcp_p_vle32_v_i32m8(&vo, output, vl) /*@ where b=output,n=channels,L=sublist({k},channels@pre,Init) */;')
# Guard: after removing proof comments, the exact tool-produced function tokens remain.
def tokens(t):return re.findall(r'[A-Za-z_]\w*|\d+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(sig+'\n'+body)==tokens(fn)
front=f'''#include "{R}/build/e2e3-workers-20261106/intrinsics-v1.6.7/rvv/rvv_contracts_vlen{V}.h"
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
struct xnn_qs8_rsum_params {{char _;}};
/*@ Import Coq Require Import RdsumRvv{V}.Types */
'''
for typ,arr in [('vint8m2_t','UChar'),('vint16m4_t','UShort'),('vint32m8_t','UInt')]:front+=f'/*@ Extern Coq (UndefStructPred{typ}:Z -> Assertion) */\n'
front+=extern+f'\n/*@ include strategies "{P}/proof/c/ReadMap/rdsum.strategies" */\n'
(D/'kernel.c').write_text(front+sig+'\n'+contract+'\n'+body)
(D/'contract.txt').write_text(contract+'\n')
types='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
'''
for typ,arr in [('vint8m2_t','UChar'),('vint16m4_t','UShort'),('vint32m8_t','UInt')]:types+=f'Definition UndefStructPred{typ}(p:Z):Assertion := {arr}Array.undef_full (&(p # "{typ}" ->ₛ "s")) {N}.\n'
(D/'Types.v').write_text(types)
