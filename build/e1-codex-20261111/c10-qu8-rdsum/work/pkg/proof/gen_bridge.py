"""A public comparator uses the exact shared kernel postcondition.

Its call contracts are linked to typed body certificates by the final gate;
the comparator alone does not establish the kernel bodies.
"""
import argparse
from pathlib import Path
from paths import PKG, LIB

p=argparse.ArgumentParser()
p.add_argument('--out',required=True)
p.add_argument('--vlen',type=int,choices=[128,256,512],required=True)
a=p.parse_args()
R=Path(a.out).resolve();R.mkdir(parents=True,exist_ok=False)
contract=(PKG/'spec/public-contract.template').read_text().replace('@N@',str(a.vlen//4))
signature='(size_t rows,size_t channels,const uint8_t *input,size_t input_stride,const uint8_t *zero,uint32_t *output,const struct xnn_qs8_rsum_params *params)'
head=(LIB/'neon/neon_contracts.h').read_text()+'\n'+(PKG/'proof/c/Neon/model.h').read_text()+'\nstruct xnn_qs8_rsum_params {char _;};\n'
s=head+'void test_neon'+signature+'\n'+contract+';\nvoid test_rvv'+signature+'\n'+contract+';\n'
s+=(PKG/'spec/compare.inc').read_text()+'\n'
s+='''
int equivalent(size_t rows,size_t channels,const uint8_t *input,size_t input_stride,const uint8_t *zero,uint32_t *left,uint32_t *right,const struct xnn_qs8_rsum_params *params)
'''
pre,post=contract.split(' Ensure ')
pre=pre.replace('0 < output','0 < left && 0 < right').replace('UIntArray::full(output,channels,Init)','UIntArray::full(left,channels,Init) * UIntArray::full(right,channels,Init)')
result='rd_results(M,input@pre,rows@pre,channels@pre,input_stride@pre,Init)'
s+=pre+' Ensure __return==1 && rd_mem(M) * UIntArray::full(left@pre,channels@pre,'+result+') * UIntArray::full(right@pre,channels@pre,'+result+') */\n'
s+='''{
 test_neon(rows,channels,input,input_stride,zero,left,params) /*@ where M=M,Init=Init,vf=vf */;
 test_rvv(rows,channels,input,input_stride,zero,right,params) /*@ where M=M,Init=Init,vf=vf */;
 return rdsum_equal_u32(channels,left,right) /*@ where L=rd_results(M,input,rows,channels,input_stride,Init) */;
}
'''
(R/'bridge.c').write_text(s)
print(R/'bridge.c')
