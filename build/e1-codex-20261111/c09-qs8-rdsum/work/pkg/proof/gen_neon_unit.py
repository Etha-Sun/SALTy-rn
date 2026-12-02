#!/usr/bin/env python3
import argparse,re
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--full-invariants',action='store_true');a.add_argument('--lowered',required=True);a.add_argument('--out-dir',required=True);args=a.parse_args();D=Path(args.out_dir).resolve();D.mkdir(parents=True,exist_ok=True)
text=Path(args.lowered).read_text();fn=text[text.index('void test_neon('):];i=fn.index('{');sig,body=fn[:i].rstrip(),fn[i:]
k='(channels@pre-channels)';start='(rows@pre-r)';count='e1_done(r,current_batch)';progress='(e1_min252(r)-current_batch)'
common=['rows==rows@pre','0<rows@pre','rows@pre<=16777216','0<channels@pre','channels@pre<=4611686018427387903','0<=channels','channels<=channels@pre','input_stride==input_stride@pre','0<=input_stride','input_stride<=18446744073709551615','zero==zero@pre','params==params@pre','input@pre>0','output@pre>0','Zlength(Init)==channels@pre','e1_C005(rows@pre,Init)','e1_inputs(M,input@pre,rows@pre,channels@pre,input_stride@pre)','e1_zero(M,zero@pre,rows@pre,channels@pre)', 'input_increment==e1_u64(7*input_stride)']
ptr=[f'input==input@pre+{k}',f'output==output@pre+{k}*sizeof(int)']
heap=['rd_mem(M)',f'IntArray::full(output@pre,{k},e1_prefix(M,input@pre,rows@pre,input_stride@pre,{k},Init))',f'IntArray::full(output,channels,sublist({k},channels@pre,Init))']
def wide(tail=False,done=start):return [f'UIntArray::full({r}.s,4,e1_v32(M,input@pre,input_stride@pre,{k}+{off},{done},4))' for r,off in ([('vacc0',0),('vacc1',4)] if tail else [('vacc0',0),('vacc4',4),('vacc8',8),('vacc12',12)])]
def narrow(tail=False):return [f'UShortArray::full({r}.s,8,e1_v16(M,input@pre,input_stride@pre,{k}+{off},{start},{count},8))' for r,off in ([('vacc16',0)] if tail else [('vacc16_0',0),('vacc16_8',8)])]
def anno(kind,pures,sp,ex=''):
 if args.full_invariants and kind=='Inv':kind='Inv Assert'
 return '/*@ '+kind+' '+('exists '+ex+', ' if ex else '')+' && '.join('('+p+')' for p in pures)+' && '+' * '.join(sp)+' */\n'
def row(tail=False):
 ps=common+ptr+['0<channels','channels<16' if tail else '16<=channels','0<=r','r<=rows@pre','e1_progress(rows@pre,r)']+[f'e1_ptr_gate(r,i{j},e1_u64((size_t)input+({start}+{j})*input_stride))' for j in range(7)]
 if tail:ps+=['0<=num_batches','num_batches==e1_ceil252(r)']
 return anno('Inv',ps,heap+wide(tail))
def inner(tail=False):
 ps=common+ptr+['0<channels','channels<16' if tail else '16<=channels','0<r','r<=rows@pre','(rows@pre-r)%252==0','-6<=current_batch','current_batch<=e1_min252(r)','(e1_min252(r)-current_batch)%7==0']+[f'e1_inner_gate(r,current_batch,i{j},e1_u64((size_t)input+({start}+{progress}+{j})*input_stride))' for j in range(7)]
 if tail:ps+=['0<num_batches','num_batches==e1_ceil252(r)']
 return anno('Inv',ps,heap+wide(tail)+narrow(tail))
anchor='  for (; channels >= 16; channels -= 16) {';assert body.count('\n'+anchor)==1;body=body.replace('\n'+anchor,'\n'+anno('Inv',common+ptr,heap)+anchor)
anchor='    while (r > 0) {';assert body.count('\n'+anchor)==1;body=body.replace('\n'+anchor,'\n'+row()+anchor)
anchor='      for (; num_batches > 0; --num_batches) {';assert body.count('\n'+anchor)==1;body=body.replace('\n'+anchor,'\n'+row(True)+anchor)
for tail,anchor in [(False,'      for (int current_batch = min(r, 252); current_batch > 0; current_batch -= 7) {'),(True,'        for (int current_batch = min(r, 252); current_batch > 0; current_batch -= 7) {')]:
 assert body.count('\n'+anchor)==1;body=body.replace('\n'+anchor,'\n'+inner(tail)+anchor)
# Establish all load windows after the zero-row selections, before any per-iteration vector locals.
for tail,anchor in [(False,'        int8x8_t vin0;'),(True,'          int8x8_t vin0;')]:
 assert body.count('\n'+anchor)==1
 ps=common+ptr+['0<channels','channels<16' if tail else '16<=channels','0<r','r<=rows@pre','(rows@pre-r)%252==0','0<current_batch','current_batch<=e1_min252(r)','(e1_min252(r)-current_batch)%7==0']
 # A pointer may name its actual row or the zero row at the last partial group.
 for j in range(7):ps+=[f'e1_inner_gate(r,current_batch,i{j},e1_u64((size_t)input+({start}+{progress}+{j})*input_stride))' if j==0 else f'e1_selected(current_batch,{j},i{j},e1_u64((size_t)input+({start}+{progress}+{j})*input_stride),zero)']
 ps += [f'rd_window(M,i{j},{8 if tail else 16})' for j in range(7)]
 if tail:ps+=['0<num_batches','num_batches==e1_ceil252(r)']
 body=body.replace('\n'+anchor,'\n'+anno('Assert',ps+[f'i{j}==ip{j}' for j in range(7)],heap+wide(tail)+narrow(tail),' '.join(f'(ip{j}:Z)' for j in range(7)))+anchor)
# Join each zero-selection branch before the next one; annotations only.
for tail in (False,True):
 indent='          ' if tail else '        '
 for selected in range(1,7):
  condition=f'current_batch < {selected+1}' if selected%2 else f'current_batch <= {selected}'
  anchor=indent+f'if ({condition}) {{\n'+indent+f'  i{selected} = zero;\n'+indent+'}'
  assert body.count('\n'+anchor)==1
  ps=common+ptr+['0<channels','channels<16' if tail else '16<=channels','0<r','r<=rows@pre','(rows@pre-r)%252==0','0<current_batch','current_batch<=e1_min252(r)','(e1_min252(r)-current_batch)%7==0']
  for j in range(7):
   expected=f'e1_u64((size_t)input+({start}+{progress}+{j})*input_stride)'
   ps+=[f'e1_selected(current_batch,{j},i{j},{expected},zero)' if 0<j<=selected else f'e1_inner_gate(r,current_batch,i{j},{expected})']
  if tail:ps+=['0<num_batches','num_batches==e1_ceil252(r)']
  body=body.replace('\n'+anchor,'\n'+anchor+'\n'+anno('Assert',ps+[f'i{j}==ip{j}' for j in range(7)],heap+wide(tail)+narrow(tail),' '.join(f'(ip{j}:Z)' for j in range(7))))
# Tail-bit cut uses one outer disjunction and existential 0/1 bits (as in W22).
anchor='      if (channels >= 8) {'
assert body.count('\n'+anchor)==1
tail_store_bounds=['((channels&4)==0 || ((channels&4)==4 && 4<=channels))','((channels&2)==0 || ((channels&2)==2 && 2<=channels-(channels&4)))','((channels&1)==0 || ((channels&1)==1 && 1<=channels-(channels&4)-(channels&2)))']
ps=common+ptr+tail_store_bounds+['0<channels','channels<16','r==0','num_batches==0','0<=b4','b4<=1','0<=b2','b2<=1','0<=b1','b1<=1','(channels&4)==4*b4','(channels&2)==2*b2','(channels&1)==b1','((channels<8 && channels==4*b4+2*b2+b1) || (8<=channels && channels==8+4*b4+2*b2+b1))']+[f'i{j}==ip{j}' for j in range(7)]
ex='(b4:Z) (b2:Z) (b1:Z) '+' '.join(f'(ip{j}:Z)' for j in range(7))
body=body.replace('\n'+anchor,'\n'+anno('Assert',ps,heap+wide(True,'rows@pre'),ex)+anchor)
# Refine the already established bit decomposition on the channels<8 branch.
anchor='      } else {\n        if (channels & 4) {'
assert body.count('\n'+anchor)==1
ps=common+ptr+tail_store_bounds+['0<channels','channels<8','r==0','num_batches==0','0<=b4','b4<=1','0<=b2','b2<=1','0<=b1','b1<=1','(channels&4)==4*b4','(channels&2)==2*b2','(channels&1)==b1','channels==4*b4+2*b2+b1']+[f'i{j}==ip{j}' for j in range(7)]
body=body.replace('\n'+anchor,'\n      } else {\n'+anno('Assert',ps,heap+wide(True,'rows@pre'),ex)+'        if (channels & 4) {')
# The do invariant is syntactically between } and while, as required by QCP.
anchor='    } while (channels != 0);';assert body.count('\n'+anchor)==1
ps=common+['channels<16',f'e1_ptr_gate(channels,input,input@pre+{k})',f'e1_ptr_gate(channels,output,output@pre+{k}*sizeof(int))']
body=body.replace('\n'+anchor,'\n'+'    }\n'+anno('Inv Assert',ps,heap)+' while (channels != 0);')
# Load contracts are borrowed verbatim from the library, with explicit window bindings.
pat=r'qcpo_vld1_s8\(&([A-Za-z0-9_]+), &i([0-6])\[(0|8)\]\);'
def read(m):
 tail=m.start()>body.index('if (channels != 0)');n=8 if tail else 16
 return m.group(0)[:-1]+f' /*@ where base=i{m[2]},n={n},idx={m[3]},L=rd_read(M,i{m[2]},{n}) */;'
body=re.sub(pat,read,body)
# Main output reads use moving o; tail reads use output and the 4-channel bit.
occ=0
pat=r'qcpo_vld1q_s32\(&([A-Za-z0-9_]+), ([^;]+)\);'
def read32(m):
 global occ
 if m[2]=='o':idx=4*occ;occ+=1;base='output';n='channels';L=f'sublist({k},channels@pre,Init)'
 else:idx=4 if m[2].replace(' ','')=='output+4' else 0;base='output';n='channels';L=f'sublist({k},channels@pre,Init)'
 return m.group(0)[:-1]+f' /*@ where base={base},n={n},idx={idx},L={L} */;'
body=re.sub(pat,read32,body)
body=re.sub(r'qcpo_vld1_s32\(&([A-Za-z0-9_]+), output\);',lambda m:m.group(0)[:-1]+f' /*@ where base=output,n=channels-(channels&4),idx=0,L=sublist({k}+(channels&4),channels@pre,Init) */;',body)
body=re.sub(r'qcpo_vst1q_s32\([^;]+\);',lambda m:m.group(0)[:-1]+' /*@ where m=4 */;',body)
body=re.sub(r'qcpo_vst1_s32\([^;]+\);',lambda m:m.group(0)[:-1]+' /*@ where m=2 */;',body)
contract=(P/'spec.c').read_text();contract=contract[contract.index('/*@ With (M:RDMap)'):];contract=contract[:contract.index('*/')+2];contract=contract.replace('&& e1_C005(rows,Init)','&& Zlength(Init)==channels && e1_C005(rows,Init)')
# Exact source-token check: only loop/where/assert comments were added.
def tokens(t):return re.findall(r'[A-Za-z_]\w*|\d+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(sig+'\n'+body)==tokens(fn)
pre=text[:text.index('void test_neon(')]
# The type/prototype frontend is unchanged tool output. Add only known scalar helper contracts.
scalar=(P/'proof/scalar_helpers.c').read_text()
for name in ('min','doz'):
 c=re.search(r'size_t '+name+r'\([^)]*\)\s*(/\*@.*?\*/)',scalar,re.S).group(1)
 pre=re.sub(r'(static inline size_t '+name+r'\([^)]*\))\s*\{',r'\1\n'+c+'\n{',pre)
# The frozen frontend declares floor; use its published declaration and contract.
pre=pre.replace('double floor(double);', '')
pre=re.sub(r'unsigned long long\s*\(qcp_floor_u64\)\s*\(unsigned long long x\);', '', pre)
front=f'''#include "{P}/proof/c/ReadMap/rdsum_def.h"
/*@ Import Coq Require Import Qs8Rdsum.NeonState NeonLib.NeonLib RdsumNeon.Types */
'''
# Emit the original scalar/type frontend before the library contracts, whose types it declares.
front=pre+'\n#define NEON_TYPES_H\n'+front+f'#include "{R}/build/e2e3-workers-20261106/intrinsics-v1.6.7/neon/neon_contracts.h"\n'+f'#include "{R}/build/e2e3-workers-20261106/intrinsics-v1.6.7/common/common_contracts.h"\n'
# Select the published two-input vext specification; QCP otherwise selects its later same-address overload.
shared=(R/'build/e2e3-workers-20261106/intrinsics-v1.6.7/neon/neon_contracts.h').read_text()
vext_default=next(line for line in shared.splitlines() if line.startswith('void qcpo_vextq_s32(') and '/*@ With' in line)
front+='\n'+vext_default+'\n'
rvvext=(P/'proof/gen_rvv_unit.py').read_text();rvvext=rvvext[rvvext.index("extern='''")+10:];rvvext=rvvext[:rvvext.index("'''")]
front+=rvvext+'\n/*@ Extern Coq (e1_min252:Z -> Z) (e1_ceil252:Z -> Z) (e1_done:Z -> Z -> Z) (e1_u64:Z -> Z) (e1_ptr_gate:Z -> Z -> Z -> Prop) (e1_inner_gate:Z -> Z -> Z -> Z -> Prop) (e1_progress:Z -> Z -> Prop) (e1_selected:Z -> Z -> Z -> Z -> Z -> Prop) */\n'
for typ,n,arr in [('int8x8_t',8,'UChar'),('int16x8_t',8,'UShort'),('int16x4_t',4,'UShort'),('int32x4_t',4,'UInt'),('int32x2_t',2,'UInt')]:front+=f'/*@ Extern Coq (UndefStructPred{typ}:Z -> Assertion) */\n'
front+=f'/*@ include strategies "{P}/proof/c/ReadMap/rdsum.strategies" */\n'
(D/'kernel.c').write_text(front+sig+'\n'+contract+'\n'+body);(D/'contract.txt').write_text(contract+'\n')
types='''From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
'''
for typ,n,arr in [('int8x8_t',8,'UChar'),('int16x8_t',8,'UShort'),('int16x4_t',4,'UShort'),('int32x4_t',4,'UInt'),('int32x2_t',2,'UInt')]:types+=f'Definition UndefStructPred{typ}(p:Z):Assertion := {arr}Array.undef_full (&(p # "{typ}" ->ₛ "s")) {n}.\n'
(D/'Types.v').write_text(types)
