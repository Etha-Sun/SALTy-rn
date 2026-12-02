#!/usr/bin/env python3
"""Build comparator/spec units using the exact kernel contract text."""
import argparse
from pathlib import Path
import re
PKG=Path(__file__).resolve().parents[1]; REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6'
p=argparse.ArgumentParser();p.add_argument('--kernel-unit',type=Path,required=True);p.add_argument('--out-dir',type=Path,required=True)
a=p.parse_args();out=a.out_dir.resolve();out.mkdir(parents=True,exist_ok=True)
unit=a.kernel_unit.read_text();contract=(a.kernel_unit.parent/'contract.txt').read_text()
start=unit.index('struct xnn_qu8_add_minmax_params {');end=unit.index('} scalar;',start)+len('} scalar;');end=unit.index('};',end)+2
params=unit[start:end]
frontend='typedef unsigned char uint8_t; typedef short int16_t; typedef int int32_t; typedef unsigned long long size_t;\n'+params+'\n'
frontend+='''/*@ Import Coq Require Import C13.Quantized */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (UCharArray::full:Z -> Z -> list Z -> Assertion)
 (UCharArray::undef_full:Z -> Z -> Assertion)
 (Zlength:{A} -> list A -> Z) (vsl_ok:Z -> (Z -> Z) -> Prop)
 (c13_values: Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z) */
'''
decls=[]
for name in ['test_neon','test_rvv']:
 decls.append('void '+name+'(size_t batch,const uint8_t* input_a,const uint8_t* input_b,uint8_t* output,const struct xnn_qu8_add_minmax_params* restrict params)\n'+contract+';\n')
compare='''int compare_outputs(size_t n,const uint8_t* left,const uint8_t* right)
/*@ With (L:list Z)
 Require 0<n && n<=18446744073709551608 && UCharArray::full(left,n,L) * UCharArray::full(right,n,L)
 Ensure __return==1 && UCharArray::full(left@pre,n@pre,L) * UCharArray::full(right@pre,n@pre,L) */
{
 size_t i=0;
 /*@ Inv 0<=i && i<=n && n==n@pre && left==left@pre && right==right@pre &&
     0<n && n<=18446744073709551608 && UCharArray::full(left,n,L) * UCharArray::full(right,n,L) */
 while(i<n) {
   if(left[i]!=right[i]) return 0;
   i++;
 }
 return 1;
}
'''
# Duplicate the output resources in the common pre/post; all other contract
# tokens and numeric bounds are retained, with one consistent batch->n rename.
req,ens=contract.split(' Require ',1)[1].split(' Ensure ',1)
ens=ens.rsplit(' */',1)[0]
withpart=contract.split(' Require ',1)[0].removeprefix('/*@ With ')
req=req.replace('output!=0','left!=0 && right!=0')
req=req.replace('UCharArray::undef_full(output,batch)','UCharArray::undef_full(left,batch) * UCharArray::undef_full(right,batch)')
post_output=re.search(r'UCharArray::full\(output@pre,batch@pre,c13_values\([^\n]*?\)\)',ens)[0]
ens=ens.replace(post_output,post_output.replace('output@pre','left@pre')+' * '+post_output.replace('output@pre','right@pre'))
req=re.sub(r'\bbatch\b','n',req);ens=re.sub(r'\bbatch\b','n',ens)
spec='''int equivalent(size_t n,const uint8_t* input_a,const uint8_t* input_b,uint8_t* left,uint8_t* right,const struct xnn_qu8_add_minmax_params* params)
'''+f'/*@ With {withpart}\n Require {req}\n Ensure __return==1 && {ens} */\n'+'''{
 test_neon(n,input_a,input_b,left,params);
 test_rvv(n,input_a,input_b,right,params);
 return compare_outputs(n,left,right);
}
'''
(out/'comparator.c').write_text(frontend+compare)
(out/'spec.c').write_text(frontend+'\n'.join(decls)+'\n'+compare+spec)
(out/'kernel-contract.txt').write_text(contract)
(out/'equivalent-body.c').write_text(spec)
print(out/'spec.c')
