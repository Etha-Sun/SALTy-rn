#!/usr/bin/env python3
import argparse
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--out',required=True);args=a.parse_args();V=args.vlen;N=V//4
shared=(P/'spec.c').read_text();contract=shared[shared.index('/*@ With'):]
s='''typedef unsigned long long size_t;
typedef signed char int8_t;
typedef int int32_t;
struct xnn_qs8_rsum_params {char unused;};
/*@ Import Coq Require Import Qs8Rsum.Model VektoRvv.RvvModel */
/*@ Extern Coq (rs_c004:Z -> Z -> Prop) (rs_prefix:list Z -> Z -> Z)
(CharArray::full:Z -> Z -> list Z -> Assertion)
(vsl_ok:Z -> (Z -> Z) -> Prop) */
'''
s+='void test_neon(size_t batch,const int8_t* input,int32_t* output,const struct xnn_qs8_rsum_params* restrict params)\n'+contract+';\n'
rc=contract.replace('(Init:Z)','(Init:Z) (vf:Z -> Z)').replace('&& rs_c004(batch,Init)',f'&& rs_c004(batch,Init) && vsl_ok({N},vf)')
s+='void test_rvv(size_t batch,const int8_t* input,int32_t* output,const struct xnn_qs8_rsum_params* restrict params)\n'+rc+';\n'
s+=f'''int equivalent(size_t batch,const int8_t* input,int32_t init,int32_t* a,int32_t* b,const struct xnn_qs8_rsum_params* params)
/*@ With (L:list Z) (vf:Z -> Z)
Require input>0 && params>0 && a>0 && b>0 && 0<batch && batch<=16777216 && rs_c004(batch,init) && vsl_ok({N},vf) && CharArray::full(input,batch+15,L) * data_at(a,int,init) * data_at(b,int,init)
Ensure __return==1 && CharArray::full(input@pre,batch@pre+15,L) * data_at(a@pre,int,init@pre+rs_prefix(L,batch@pre)) * data_at(b@pre,int,init@pre+rs_prefix(L,batch@pre)) */
{{
 test_neon(batch,input,a,params) /*@ where L=L,Init=init */;
 test_rvv(batch,input,b,params) /*@ where L=L,Init=init,vf=vf */;
 return *a==*b;
}}
'''
Path(args.out).write_text(s)
