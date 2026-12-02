#!/usr/bin/env python3
import argparse,re
from pathlib import Path
P=Path(__file__).resolve().parents[1]
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--rvv-contract',required=True);a.add_argument('--out',required=True);args=a.parse_args();N=args.vlen//4
spec=(P/'spec.c').read_text();head=spec[:spec.index('void test_neon(')].replace('Require Import Qs8Rdsum.Spec','Require Import Qs8Rdsum.MemoryModel Qs8Rdsum.Spec VektoRvv.RvvModel')
head+='\n/*@ Extern Coq (vsl_ok : Z -> (Z -> Z) -> Prop) */\n'
A=spec[spec.index('void test_neon('):spec.index('void test_rvv(')].strip();A=A.replace('&& e1_C005(rows,Init)', '&& Zlength(Init)==channels && e1_C005(rows,Init)')
Bsig=spec[spec.index('void test_rvv('):];Bsig=Bsig[:Bsig.index('/*@')].strip()
B=Bsig+'\n'+Path(args.rvv_contract).read_text().strip()+';\n'
cmp=(P/'proof/c/Bridge/public_compare.c').read_text();idx=cmp.index('int rdsum_equal_i32');cmp=cmp[idx:];cmp=cmp[:cmp.index('{')].strip()+';\n'
common=f'''0<rows && rows<=18446744073709551615 && 0<channels && channels<=4611686018427387903 && 0<=input_stride && input_stride<=18446744073709551615 && input>0 && left>0 && right>0 && Zlength(Init)==channels && e1_C005(rows,Init) && e1_inputs(M,input,rows,channels,input_stride) && e1_zero(M,zero,rows,channels) && vsl_ok({N},vf)'''
result='e1_results(M,input@pre,rows@pre,channels@pre,input_stride@pre,Init)'
body=f'''
int equivalent(size_t rows,size_t channels,const int8_t *input,size_t input_stride,const int8_t *zero,int32_t *left,int32_t *right,const struct xnn_qs8_rsum_params *params)
/*@ With (M:RDMap) (Init:list Z) (vf:Z -> Z)
 Require {common} && rd_mem(M) * IntArray::full(left,channels,Init) * IntArray::full(right,channels,Init)
 Ensure __return==1 && rd_mem(M) * IntArray::full(left@pre,channels@pre,{result}) * IntArray::full(right@pre,channels@pre,{result}) */
{{
 test_neon(rows,channels,input,input_stride,zero,left,params) /*@ where M=M,Init=Init */;
 test_rvv(rows,channels,input,input_stride,zero,right,params) /*@ where M=M,Init=Init,vf=vf */;
 return rdsum_equal_i32(channels,left,right) /*@ where L=e1_results(M,input,rows,channels,input_stride,Init) */;
}}
'''
Path(args.out).write_text(head+A+'\n'+B+'\n'+cmp+'\n'+body)
