#!/usr/bin/env python3
"""Compose the exact two generated whole-function contracts, without bodies."""
import argparse,re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import neon
PKG=Path(__file__).resolve().parents[2]

def declaration(source,name):
 s=Path(source).read_text();a=s.index('void '+name+'(');b=s.index('{',a)
 out=s[a:b].rstrip()
 assert out.count('/*@ With')==1 and 'Require' in out and 'Ensure' in out
 return out+';\n'

def generate(vlen,neon_unit,rvv_unit,out):
 N=vlen//16
 A=declaration(neon_unit,'test_neon');B=declaration(rvv_unit,'xnn_x32_transposec_ukernel__8xv2_rvv')
 R='xt_result(IN,OLD,BW,BH,IS,OS)'
 heap=lambda cur:f'UIntArray::full(PI,{neon.NI},IN) * UIntArray::mixed_full(PO,{neon.NO},{cur})'
 domain=neon.FP+f' && vsl_ok({N},vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH'
 params='(BW:Z) (BH:Z) (IS:Z) (OS:Z) (PI:Z) (PO:Z) (vf:Z->Z) (IN:list Z) (OLD:list (option Z))'
 args='input,output,input_stride,output_stride,block_width,block_height'
 bindings='BW=BW,BH=BH,IS=IS,OS=OS,PI=PI,PO=PO,IN=IN'
 text=f'''/* Public sequential composition. Complete body certificates are required
 * for both declarations below. The output option-valued frame is preserved. */
#include "contracts/unified/rvv/rvv_contracts_vlen{vlen}.h"
'''+neon.decls()+'#define XNN_OOB_READS\n'+'/*@ include strategies "arrays.strategies" */\n'+A+B+f'''
int equivalent(const uint32_t* input,uint32_t* output,size_t input_stride,
 size_t output_stride,size_t block_width,size_t block_height)
/*@ With {params}
 Require {domain} && {heap('OLD')}
 Ensure __return==1 && {heap(R)} */
{{
 test_neon({args}) /*@ where {bindings},OLD=OLD */;
 /*@ Assert {domain} && Zlength({R})=={neon.NO} && {heap(R)} */
 xnn_x32_transposec_ukernel__8xv2_rvv({args}) /*@ where {bindings},OLD={R},vf=vf */;
 return 1;
}}
'''
 Path(out).write_text(text)
 return dict(A=A,B=B,postcondition=heap(R))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--vlen',required=True,type=int,choices=[128,256,512]);p.add_argument('--neon-unit',required=True,type=Path);p.add_argument('--rvv-unit',required=True,type=Path);p.add_argument('--out',required=True,type=Path);a=p.parse_args();generate(a.vlen,a.neon_unit,a.rvv_unit,a.out)
