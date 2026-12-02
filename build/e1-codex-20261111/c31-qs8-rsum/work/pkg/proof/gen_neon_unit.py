#!/usr/bin/env python3
import argparse,re
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);LIB=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--lowered',required=True);a.add_argument('--out-dir',required=True);args=a.parse_args();D=Path(args.out_dir).resolve();D.mkdir(parents=True,exist_ok=False)
s=Path(args.lowered).read_text();fn=s[s.index('void test_neon('):];i=fn.index('{');sig,body=fn[:i],fn[i:]
common=['0<batch@pre','batch@pre<=16777216','rs_c004(batch@pre,Init)','0<=batch','batch<=batch@pre','output==output@pre','params==params@pre','input@pre>0','output@pre>0','params@pre>0']
heap=['CharArray::full(input@pre,batch@pre+15,L)','data_at(output,int,Init)','CharArray::full(onemask_table,32,rs_mask)']
def inv(ps,rs,ex):return '/*@ Inv exists '+ex+', '+' && '.join('('+p+')'for p in common+ps)+' && '+' * '.join(heap+rs)+' */\n'
body=body.replace('  for (; batch >= 2048;',inv(['input==input@pre+batch@pre-batch','rs_wide(L,batch@pre-batch,W)'],['UIntArray::full(vacc0.s,4,W)'],'(W:list Z)')+'  for (; batch >= 2048;')
body=body.replace('    for (size_t current_batch = 2048;',inv(['2048<=batch','0<=current_batch','current_batch<=2048','current_batch%16==0','input==input@pre+batch@pre-batch+2048-current_batch','rs_wide(L,batch@pre-batch,W)','rs_narrow(L,batch@pre-batch,2048-current_batch,A)'],['UIntArray::full(vacc0.s,4,W)','UShortArray::full(vacc16_0.s,8,A)'],'(W:list Z) (A:list Z)')+'    for (size_t current_batch = 2048;')
# current_batch is initialized by the for initializer; invariant is evaluated after it.
body=body.replace('    for (; batch >= 16;',inv(['batch<2048','0<=start','start<=batch@pre','batch@pre-start<2048','batch<=batch@pre-start','(batch@pre-start-batch)%16==0','input==input@pre+batch@pre-batch','rs_wide(L,start,W)','rs_narrow(L,start,batch@pre-start-batch,A)'],['UIntArray::full(vacc0.s,4,W)','UShortArray::full(vacc16.s,8,A)'],'(start:Z) (W:list Z) (A:list Z)')+'    for (; batch >= 16;')
body=re.sub(r'qcpo_vld1q_s8\(&([A-Za-z0-9_]+), input\);',lambda m:m.group(0)[:-1]+' /*@ where base=input@pre,n=batch@pre+15,idx=input-input@pre,L=L */;',body)
body=body.replace('qcpo_vld1q_s8(&vonemask, &onemask_table[16 - batch]);','qcpo_vld1q_s8(&vonemask, &onemask_table[16 - batch]) /*@ where base=onemask_table,n=32,idx=16-batch,L=rs_mask */;')
contract='''/*@ With (L:list Z) (Init:Z)
Require input>0 && output>0 && params>0 && 0<batch && batch<=16777216 && rs_c004(batch,Init) && CharArray::full(input,batch+15,L) * data_at(output,int,Init)
Ensure CharArray::full(input@pre,batch@pre+15,L) * data_at(output@pre,int,Init+rs_prefix(L,batch@pre)) */'''
front=f'''#include "{LIB}/neon/neon_contracts.h"
struct xnn_qs8_rsum_params {{char unused;}};
/*@ Import Coq Require Import Qs8Rsum.Model RsumNeon.Types */
/*@ Extern Coq (rs_c004:Z -> Z -> Prop) (rs_prefix:list Z -> Z -> Z)
 (rs_wide:list Z -> Z -> list Z -> Prop)
 (rs_narrow:list Z -> Z -> Z -> list Z -> Prop) (rs_mask:list Z) */
'''
for typ in ('int8x16_t','int16x8_t','int32x4_t'):front+=f'/*@ Extern Coq (UndefStructPred{typ}:Z -> Assertion) */\n'
front+=f'/*@ include strategies "{P}/proof/strategies/rsum.strategies" */\n'
# Annotations and header-only frontend only; preserve exact executable tokens.
tokens=lambda t:re.findall(r'[A-Za-z_]\w*|\d+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(sig+body)==tokens(fn)
(D/'kernel.c').write_text(front+sig+contract+'\n'+body)
types='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
'''
for typ,arr,n in [('int8x16_t','UChar',16),('int16x8_t','UShort',8),('int32x4_t','UInt',4)]:types+=f'Definition UndefStructPred{typ}(p:Z):Assertion := {arr}Array.undef_full (&(p # "{typ}" ->ₛ "s")) {n}.\n'
types+='''
Lemma local_field_address : forall(v t f:string),
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_const(eval_addr_expr(RE_addr_of(LE_var v)))(FET_alias t))f))=
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of(LE_var v))f)).
Proof. intros;apply eval_addr_expr_congr;apply RE_addr_of_congr;apply LE_arrow_field_congr;[apply eval_addr|reflexivity]. Qed.
'''
(D/'Types.v').write_text(types)

(D/'contract.txt').write_text(contract+'\n')
