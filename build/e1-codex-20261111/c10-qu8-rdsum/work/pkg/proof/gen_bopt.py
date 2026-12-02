from pathlib import Path
import re,sys
from paths import PKG, REPO, LIB
v=int(sys.argv[1]);N=v//4;out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
s=(PKG/'proof/lowered/rvv/qu8-rdsum.Bopt-rvv.lowered.c').read_text();s=s[s.index('void test_rvv('):]
pre=(PKG/'spec/public-contract.template').read_text().rstrip('\n').replace('@N@',str(N))
s=s.replace('\n{\n','\n'+pre+'\n{\n',1)
C='''Zlength(Init)<=channels@pre && channels@pre<=Zlength(Init) && rows == rows@pre && 0 < rows && rows <= 16777216 &&
 0 < channels@pre && channels@pre <= 4611686018427387903 && input_stride == input_stride@pre &&
 0 <= input_stride && input_stride <= 18446744073709551615 &&
 zero == zero@pre && params == params@pre &&
 0 <= channels && channels <= channels@pre && input@pre > 0 && output@pre > 0 &&
 input == input@pre + (channels@pre-channels) && output == output@pre + (channels@pre-channels) &&
 input_increment == b_u64(8*input_stride) &&
 rd_inputs(M,input@pre,rows@pre,channels@pre,input_stride@pre) &&
 rd_zero_condition(M,zero@pre,rows@pre,channels@pre) && vsl_ok(@N@,vf)'''.replace('@N@',str(N))
H='''rd_mem(M) * UIntArray::full(output@pre,channels@pre,b_partial(M,input@pre,rows@pre,channels@pre,input_stride@pre,(channels@pre-channels),Init))'''
V='0 < vl && vl <= '+str(N)+' && vl <= channels && vl == vsl_app(vf,channels)'
def reg32(done):return f'UIntArray::full(vacc32.s,{N},app(b_reg32(M,input@pre,input_stride@pre,(channels@pre-channels),{done},vl),T32))'
def gates(done,rem):return ' && '.join(f'b_gate({rem},{k},i{k},input+(({done})+{k})*input_stride)' for k in range(8))
def inv(pure,heap,quant=''):
 return '/*@ Inv '+('exists '+quant+', ' if quant else '')+pure+' && '+heap+' */\n'
def ass(pure,heap,quant=''):
 return '/*@ Assert '+('exists '+quant+', ' if quant else '')+pure+' && '+heap+' */\n'
s=s.replace('  while (channels > 0) {','  '+inv(C,H)+'  while (channels > 0) {')
s=s.replace('__riscv_vsetvl_e32m8(channels);','__riscv_vsetvl_e32m8(channels) /*@ where vf=vf */;')
R=C+' && '+V+' && 0 <= r && r <= rows && '+gates('rows-r','r')
s=s.replace('    while (r >= 8) {','    '+inv(R+' && Zlength(T32)=='+str(N)+'-vl',H+' * '+reg32('rows-r'),'(T32:list Z)')+'    while (r >= 8) {')
# Cut the quotient/conditional arithmetic before changing r; no C tokens are edited.
a='      r -= batch_rows;'
s=s.replace(a,'      '+ass(R+' && 8 <= batch_rows && batch_rows <= 256 && batch_rows <= r && batch_rows%8==0 && Zlength(T32)=='+str(N)+'-vl',H+' * '+reg32('rows-r'),'(T32:list Z)')+a)
B=C+' && '+V+' && 0 <= r && r < rows && 8 <= bk && bk <= 256 && bk%8==0 && 0 <= batch_rows && batch_rows <= bk && batch_rows%8==0 && r+bk <= rows && '+gates('rows-r-batch_rows','r+batch_rows')+' && Zlength(T32)=='+str(N)+'-vl && Zlength(T16)=='+str(N)+'-vl'
BH=H+' * '+reg32('rows-r-bk')+f' * UShortArray::full(vacc16.s,{N},app(b_reg16(M,input@pre,input_stride@pre,(channels@pre-channels),(rows-r-bk),(bk-batch_rows),vl),T16))'
q='(bk:Z) (T32:list Z) (T16:list Z)'
s=s.replace('      for (; batch_rows > 0; batch_rows -= 8) {','      '+inv(B,BH,q)+'      for (; batch_rows > 0; batch_rows -= 8) {\n'+ass(B+' && batch_rows>0 && '+' && '.join(f'rd_window(M,i{k},vl)' for k in range(8)),BH,q))
T=C+' && '+V+' && 0 <= r && r < 8 && r <= rows && b_gate(r,0,i0,input+(rows-r)*input_stride) && Zlength(T32)=='+str(N)+'-vl'
tq='(T32:list Z) '+' '.join(f'(ip{k}:Z)' for k in range(1,8))
T+=' && '+' && '.join(f'i{k}==ip{k}' for k in range(1,8))
s=s.replace('    for (; r > 0; r--) {','    '+inv(T,H+' * '+reg32('rows-r'),tq)+'    for (; r > 0; r--) {\n'+ass(T+' && r>0 && rd_window(M,i0,vl)',H+' * '+reg32('rows-r'),tq))
# Explicit load view bindings select the exact owned window; all contracts are shared-library originals.
s=re.sub(r'(qcp_p_vle8_v_u8m2\(&\w+, (i[0-7]), vl\))',lambda m:m[1]+f' /*@ where b={m[2]}, n=vl, L=rd_read(M,{m[2]},vl) */',s)
# Split the initialized output before read/modify/write; this is a proof assertion only.
col='(channels@pre-channels)'
O=f'b_partial(M,input@pre,rows@pre,channels@pre,input_stride@pre,{col},Init)'
HS=f'rd_mem(M) * UIntArray::full(output@pre,{col},sublist(0,{col},{O})) * UIntArray::full(output,vl,sublist({col},{col}+vl,{O})) * UIntArray::full(output+vl,channels-vl,sublist({col}+vl,channels@pre,{O}))'
s=s.replace('    vuint32m8_t vout;',ass(T+' && r==0',HS+' * '+reg32('rows'),tq)+'    vuint32m8_t vout;')
s=s.replace('qcp_p_vle32_v_u32m8(&vout, output, vl)',f'qcp_p_vle32_v_u32m8(&vout, output, vl) /*@ where b=output, n=vl, L=sublist({col},{col}+vl,{O}) */')
head=(LIB/f'rvv/rvv_contracts_vlen{v}.h').read_text()+'\n'+(PKG/'proof/c/MemoryWindow/bopt_def.h').read_text()+f'\n/*@ Import Coq Require Import Layout{v}.Layout */\n/*@ include strategies "{PKG}/proof/c/MemoryWindow/window.strategies" */\n#define assert(c) qcp_assert(c)\n#define NULL ((void*)0)\nstruct xnn_qs8_rsum_params {{char _;}};\n'
# Verify that annotation insertion leaves the entire tool-generated function token sequence unchanged.
tok=lambda x:re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',x,flags=re.S))
raw=(PKG/'proof/lowered/rvv/qu8-rdsum.Bopt-rvv.lowered.c').read_text();raw=raw[raw.index('void test_rvv('):];assert tok(s)==tok(raw)
(out/'bopt.c').write_text(head+s);print('wrote',out/'bopt.c')
