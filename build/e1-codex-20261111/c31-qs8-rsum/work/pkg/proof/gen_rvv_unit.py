#!/usr/bin/env python3
import argparse,re
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);LIB=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--lowered',required=True);a.add_argument('--out-dir',required=True);a.add_argument('--vlen',type=int,required=True);args=a.parse_args();V=args.vlen;N=V//4
D=Path(args.out_dir).resolve();D.mkdir(parents=True,exist_ok=False)
s=Path(args.lowered).read_text();fn=s[s.index('void test_rvv('):];i=fn.index('{');sig,body=fn[:i],fn[i:]
common=['0<batch@pre','batch@pre<=16777216','rs_c004(batch@pre,Init)','0<=batch','batch<=batch@pre','output==output@pre','params==params@pre','input@pre>0','output@pre>0','params@pre>0',f'vlmax=={N}',f'vsl_ok({N},vf)','input==input@pre+batch@pre-batch']
heap=['CharArray::full(input@pre,batch@pre+15,L)','data_at(output,int,Init)',f'UIntArray::full(vacc32.s,{N},W)',f'UShortArray::full(vacc16.s,{N},A)',f'UCharArray::full(vt.s,{N},T)']
def inv(ps,ex):return '/*@ Inv exists '+ex+', '+' && '.join('('+p+')' for p in common+ps)+' && '+' * '.join(heap)+' */\n'
inner=['1<=i','i<=256','0<vl',f'vl<={N}','Zlength(W)==vlmax','Zlength(A)==vlmax','Zlength(T)==vlmax']
body=body.replace('    for (size_t i = 1;',inv(inner+['rs_rwide(L,0,W)','rs_rnarrow(L,0,batch@pre-batch,i,A)'],'(W:list Z) (A:list Z) (T:list Z)')+'    for (size_t i = 1;',1)
body=body.replace('    while (batch > 0) {',inv(['0<=start','start<=batch@pre-batch','1<=it','it<=256','0<vl',f'vl<={N}','Zlength(W)==vlmax','Zlength(A)==vlmax','Zlength(T)==vlmax','rs_rwide(L,start,W)','rs_rnarrow(L,start,batch@pre-batch-start,it,A)'],'(start:Z) (it:Z) (W:list Z) (A:list Z) (T:list Z)')+'    while (batch > 0) {')
body=body.replace('      for (size_t i = 1;',inv(inner+['0<=start','start<=batch@pre-batch','rs_rwide(L,start,W)','rs_rnarrow(L,start,batch@pre-batch-start,i,A)'],'(start:Z) (W:list Z) (A:list Z) (T:list Z)')+'      for (size_t i = 1;')
body=body.replace('__riscv_vsetvl_e8m2(batch);','__riscv_vsetvl_e8m2(batch) /*@ where vf=vf */;')
body=body.replace('qcp_p_vle8_v_i8m2(&vt, input, vl);','qcp_p_vle8_v_i8m2(&vt, input, vl) /*@ where b=input@pre,n=batch@pre+15,L=L */;')
contract=f'''/*@ With (L:list Z) (Init:Z) (vf:Z -> Z)
Require input>0 && output>0 && params>0 && 0<batch && batch<=16777216 && rs_c004(batch,Init) && vsl_ok({N},vf) && CharArray::full(input,batch+15,L) * data_at(output,int,Init)
Ensure CharArray::full(input@pre,batch@pre+15,L) * data_at(output@pre,int,Init+rs_prefix(L,batch@pre)) */'''
front=f'''#include "{LIB}/rvv/rvv_contracts_vlen{V}.h"
#define assert(c) ((void)0)
#define NULL ((void*)0)
struct xnn_qs8_rsum_params {{char unused;}};
/*@ Import Coq Require Import Qs8Rsum.Model Qs8Rsum.RvvState RsumRvv{V}.Types */
/*@ Extern Coq (rs_c004:Z -> Z -> Prop) (rs_prefix:list Z -> Z -> Z)
(rs_rwide:list Z -> Z -> list Z -> Prop)
(rs_rnarrow:list Z -> Z -> Z -> Z -> list Z -> Prop) */
/*@ include strategies "{P}/proof/strategies/rsum.strategies" */
'''
types='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
'''
for typ,arr,n in [('vint8m2_t','UChar',N),('vint16m4_t','UShort',N),*[(f'vint32m{m}_t','UInt',V*m//32)for m in (1,2,4,8)]]:
 front+=f'/*@ Extern Coq (UndefStructPred{typ}:Z -> Assertion) */\n'
 types+=f'Definition UndefStructPred{typ}(p:Z):Assertion := {arr}Array.undef_full (&(p # "{typ}" ->ₛ "s")) {n}.\n'
tokens=lambda t:re.findall(r'[A-Za-z_]\w*|\d+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(sig+body)==tokens(fn)
(D/'kernel.c').write_text(front+sig+contract+'\n'+body);types+='''
Lemma local_field_address : forall(v t f:string),
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_const(eval_addr_expr(RE_addr_of(LE_var v)))(FET_alias t))f))=
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of(LE_var v))f)).
Proof. intros;apply eval_addr_expr_congr;apply RE_addr_of_congr;apply LE_arrow_field_congr;[apply eval_addr|reflexivity]. Qed.
'''
(D/'Types.v').write_text(types)

(D/'contract.txt').write_text(contract+'\n')
