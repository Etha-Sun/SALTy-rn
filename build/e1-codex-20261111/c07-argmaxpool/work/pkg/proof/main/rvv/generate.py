from pathlib import Path
import re,json,subprocess,os,argparse
parser=argparse.ArgumentParser()
parser.add_argument('--vlen',type=int,choices=(128,256,512),required=True)
for arg in ['source','out-dir','forget-strategy','pointer-strategy','neon-strategy']:parser.add_argument('--'+arg,type=Path,required=True)
a=parser.parse_args();vlen=a.vlen;pkg=Path(__file__).resolve().parents[3]
r=a.out_dir.resolve();r.mkdir(parents=True,exist_ok=True)
cap=vlen//4;stem='rvv'+str(vlen);logic='MainRvv'if vlen==128 else 'MainRvv'+str(vlen)
src=a.source.read_text();body=src[src.index('void test_rvv('):]
pix='(env_pixels(E)-output_pixels)'
getters='pixels rows channels input offset stride output index input_inc output_inc index_inc fbase pbase obase ibase'.split()
head='/*@ Import Coq Require Import ArgmaxPool.PoolEnv ArgmaxPool.RvvStructs128 */\n/*@ Extern Coq (PoolEnv :: *) */\n/*@ Extern Coq \n'
head+=' '.join(' (env_'+x+' : PoolEnv -> Z)' for x in getters)+'\n'
head+=''' (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion) (UIntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
 (some_all : {A} -> list A -> list (option A)) (some_pre : {A} -> list A -> Z -> list (option A))
 (env_F : PoolEnv -> list (option fp32)) (env_P : PoolEnv -> list Z)
 (env_O : PoolEnv -> list (option fp32)) (env_I : PoolEnv -> list (option Z))
 (pool_valid : PoolEnv -> Prop) (table_at : PoolEnv -> Z -> Z) (offset_at : PoolEnv -> Z -> Z)
 (output_at : PoolEnv -> Z -> Z) (index_at : PoolEnv -> Z -> Z) (table_ix : PoolEnv -> Z -> Z)
 (row_ptr : PoolEnv -> Z -> Z -> Z) (row_at : PoolEnv -> Z -> Z -> Z) (row_ix : PoolEnv -> Z -> Z -> Z)
 (completed_output : PoolEnv -> Z -> list (option fp32)) (completed_index : PoolEnv -> Z -> list (option Z))
 (prefix_output : PoolEnv -> Z -> Z -> list (option fp32)) (prefix_index : PoolEnv -> Z -> Z -> list (option Z))
 (row_window : PoolEnv -> Z -> Z -> Z -> Z -> list fp32)
 (uint_window_frame : Z -> Z -> list (option Z) -> Z -> Z -> Assertion)
 (float_window_frame : Z -> Z -> list (option fp32) -> Z -> Z -> Assertion)
 (output_ix : PoolEnv -> Z -> Z) (index_ix : PoolEnv -> Z -> Z)
 (written_output : PoolEnv -> Z -> Z -> Z -> list Z -> list (option fp32)) (written_index : PoolEnv -> Z -> Z -> Z -> list Z -> list (option Z))
 (regs_match : PoolEnv -> Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
 (row_match : PoolEnv -> Z -> Z -> Z -> Z -> list Z -> Prop)
 (pool_u32 : Z -> Z) (u64 : Z -> Z) */
/*@ include strategies "array_forget.strategies" */
/*@ include strategies "ptr_array.strategies" */
/*@ include strategies "neon_array.strategies" */
typedef unsigned long long uintptr_t;
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define XNN_OOB_READS
'''
def arrays(O,I,F=True):
 a=[f'PtrArray::full(env_pbase(E), Zlength(env_P(E)), env_P(E))',f'FloatArray::mixed_full(env_obase(E), Zlength(env_O(E)), {O})',f'UIntArray::mixed_full(env_ibase(E), Zlength(env_I(E)), {I})']
 if F:a.insert(0,'FloatArray::mixed_full(env_fbase(E), Zlength(env_F(E)), env_F(E))')
 return a
def common():
 return ['vsl_ok(32,vf)','pool_valid(E)','0 < pooling_elements','0 < channels', 'pooling_elements==env_rows(E)','channels==env_channels(E)','input_pixel_stride==env_stride(E)','input_increment==env_input_inc(E)','output_increment==env_output_inc(E)','index_increment==env_index_inc(E)','0<=output_pixels','output_pixels<=env_pixels(E)',f'input==table_at(E,{pix})',f'input_offset==offset_at(E,{pix})',f'output==output_at(E,{pix})',f'index==index_at(E,{pix})']
def active():return common()+['0<output_pixels','0<=c','c<=channels','0<=c_offset','c+c_offset==channels']
def sizes():return ['0<vl','vl<=c',f'vl<={cap}',f'total_byte_offset==u64(input_offset+c_offset*4)']
def prefixheap(F=True):return arrays(f'prefix_output(E,{pix},c_offset)',f'prefix_index(E,{pix},c_offset)',F)
def ann(p,h,inv=False,exist=''):
 return '/*@ '+('Inv Assert ' if inv else 'Assert ')+('exists '+exist+', 'if exist else'')+' && '.join(p)+' && '+' * '.join(h)+' */'
params='output_pixels pooling_elements channels input input_offset input_pixel_stride output index input_increment output_increment index_increment'.split()
fields='pixels rows channels input offset stride output index input_inc output_inc index_inc'.split()
req=['pool_valid(E)','vsl_ok(32,vf)','0<output_pixels','0<pooling_elements','0<channels']+[f'{a}==env_{b}(E)'for a,b in zip(params,fields)]
contract='/*@ With (E : PoolEnv) (vf : Z -> Z)\n Require '+' && '.join(req)+' && '+' * '.join(arrays('env_O(E)','env_I(E)'))+'\n Ensure '+' * '.join(arrays('completed_output(E,env_pixels(E))','completed_index(E,env_pixels(E))'))+' */'
body=body.replace(' XNN_OOB_READS\n{',' XNN_OOB_READS\n'+contract+'\n{',1)
body=body.replace('    while (c > 0) {',ann(active()+['vsl_ok(32,vf)'],prefixheap(),True)+'\n    while (c > 0) {',1)
body=body.replace('__riscv_vsetvl_e32m8(c);','__riscv_vsetvl_e32m8(c) /*@ where vf=vf */;',1)
# Force the direct pointer read to be expressed against the whole table.
readheap=[h for h in prefixheap() if not h.startswith('PtrArray::full')]+[f'PtrArray::missing_i(env_pbase(E),table_ix(E,{pix}),0,Zlength(env_P(E)),env_P(E))',f'data_at(id,float*,row_ptr(E,{pix},0))']
body=body.replace('      const float* i_ptr = *id;',ann(active()+sizes()+[f'id==env_pbase(E)+8*table_ix(E,{pix})',f'0<=table_ix(E,{pix})',f'table_ix(E,{pix})<Zlength(env_P(E))'],readheap)+'\n      const float* i_ptr = *id;',1)
addr=f'(row_ix(E,{pix},0)+c_offset)'
pre=active()+sizes()+[f'id==env_pbase(E)+8*(table_ix(E,{pix})+1)',f'i_first==env_fbase(E)+4*{addr}',f'0<vl',f'vl<=c',f'0<= {addr}',f'{addr}+vl<=Zlength(env_F(E))']
fwindow=f'FloatArray::full(i_first,vl,row_window(E,{pix},0,c_offset,vl))'
frame=f'float_window_frame(env_fbase(E), Zlength(env_F(E)),env_F(E),{addr},vl)'
body=body.replace('      qcp_p_vle32_v_f32m8(&vmax, i_first, vl);',ann(pre,prefixheap(False)+[fwindow,frame,'UIntArray::undef_full(vmax.s,32)','undef_data_at(&i_ptr,float*)'])+'\n      qcp_p_vle32_v_f32m8(&vmax, i_first, vl) /*@ where b=i_first,n=vl,L=row_window(E,'+pix+',0,c_offset,vl) */;\n'+ann(active()+sizes()+[f'id==env_pbase(E)+8*(table_ix(E,{pix})+1)',f'row_match(E,{pix},0,c_offset,vl,V)'],prefixheap()+['UIntArray::full(vmax.s,32,V)','undef_data_at(&i_ptr,float*)','undef_data_at(&i_first,float*)'],exist='(V : list Z)'),1)
# The primed row is a direct pointer-table cell, not a private read helper.
read1p=active()+sizes()+['k==pooling_elements-1','0<k','current_idx==1',f'id==env_pbase(E)+8*(table_ix(E,{pix})+1)',f'regs_match(E,{pix},c_offset,1,vl,V,I)']
read1h=[h for h in prefixheap() if not h.startswith('PtrArray::full')]+[f'PtrArray::missing_i(env_pbase(E),table_ix(E,{pix})+1,0,Zlength(env_P(E)),env_P(E))',f'data_at(id,float*,row_ptr(E,{pix},1))','UIntArray::full(vmax.s,32,V)','UIntArray::full(vidx.s,32,I)','undef_data_at(&i_ptr,float*)','undef_data_at(&i_first,float*)']
body=body.replace('        const float* i_next_ptr = *id;',ann(read1p,read1h,exist='(V : list Z) (I : list Z)')+'\n        const float* i_next_ptr = *id;',1)
# Source loop invariant describes the prefetched next row and the exact processed prefix.
row='(pooling_elements-k)'
regheap=prefixheap()+['UIntArray::full(vmax.s,32,V)','UIntArray::full(vidx.s,32,I)','undef_data_at(&i_ptr,float*)','undef_data_at(&i_first,float*)']
inner=active()+sizes()+['0<k','k<pooling_elements',f'current_idx==pool_u32({row})',f'id==env_pbase(E)+8*(table_ix(E,{pix})+{row}+1)',f'i_next_ptr==row_ptr(E,{pix},{row})',f'i_next==row_at(E,{pix},{row})+4*c_offset',f'regs_match(E,{pix},c_offset,{row},vl,V,I)']
body=body.replace('        for (; k > 2; k -= 2) {',ann(inner,regheap,True,'(V : list Z) (I : list Z)')+'\n        for (; k > 2; k -= 2) {',1)

def imply(leftp,lefth,rightp,righth):
 return '/*@ '+' && '.join(leftp)+' && '+' * '.join(lefth)+' which implies '+' && '.join(rightp)+' && '+' * '.join(righth)+' */'
def read_pure(row,ptr):
 return ['pool_valid(E)',f'0<output_pixels',f'output_pixels<=env_pixels(E)',f'0<vl',f'vl<={cap}',f'0<=c_offset',f'c_offset+vl<=env_channels(E)',f'0<={row}',f'{row}<env_rows(E)',f'{ptr}==row_at(E,{pix},{row})+4*c_offset']
def read_annotations(row,ptr):
 idx=f'(row_ix(E,{pix},{row})+c_offset)'
 pure=read_pure(row,ptr)
 globalmem='FloatArray::mixed_full(env_fbase(E),Zlength(env_F(E)),env_F(E))'
 localmem=f'FloatArray::full({ptr},vl,row_window(E,{pix},{row},c_offset,vl))'
 frame=f'float_window_frame(env_fbase(E),Zlength(env_F(E)),env_F(E),{idx},vl)'
 rhs=pure+[f'{ptr}==env_fbase(E)+4*{idx}',f'0<= {idx}',f'{idx}+vl<=Zlength(env_F(E))']
 return imply(pure,[globalmem],rhs,[localmem,frame]),imply(pure,[localmem,frame],pure,[globalmem])
# All later loads borrow only the active Some window, then return every cell.
loadspec=[('vi0','i_next',row),('vi1','i_next1',f'({row}+1)'),('vi','i_next',row),('vi','i_next','(pooling_elements-1)')]
start=0
for var,ptr,rr in loadspec:
 call=f'qcp_p_vle32_v_f32m8(&{var}, {ptr}, vl);'
 at=body.index(call,start);before,after=read_annotations(rr,ptr)
 bound=f'qcp_p_vle32_v_f32m8(&{var}, {ptr}, vl) /*@ where b={ptr},n=vl,L=row_window(E,{pix},{rr},c_offset,vl) */;'
 new=before+'\n'+bound+'\n'+after
 body=body[:at]+new+body[at+len(call):];start=at+len(new)
# Direct table reads in the unrolled body and remainder.
def table_annotations(rr):
 q=f'(table_ix(E,{pix})+{rr})';addr=f'(env_pbase(E)+8*{q})'
 pure=['pool_valid(E)','0<output_pixels','output_pixels<=env_pixels(E)',f'0<= {rr}',f'{rr}<env_rows(E)',f'id=={addr}']
 full='PtrArray::full(env_pbase(E),Zlength(env_P(E)),env_P(E))'
 missing=f'PtrArray::missing_i(env_pbase(E),{q},0,Zlength(env_P(E)),env_P(E))'
 store=f'data_at(id,float*,row_ptr(E,{pix},{rr}))'
 store_after=f'data_at({addr},float*,row_ptr(E,{pix},{rr}))'
 pre=imply(pure,[full],pure+[f'0<= {q}',f'{q}<Zlength(env_P(E))'],[missing,store])
 postpure=pure[:-1]+[f'id=={addr}+8']
 post=imply(postpure,[missing,store_after],postpure,[full])
 return pre,post
calls=[('const float* i_next_ptr1',f'({row}+1)'),('i_next_ptr',f'({row}+2)'),('i_next_ptr','(pooling_elements-1)')]
start=body.index('for (; k > 2;')
for var,rr in calls:
 call=f'{var} = *id; id += 1;';at=body.index(call,start);before,after=table_annotations(rr)
 new=before+'\n'+call+'\n'+after;body=body[:at]+new+body[at+len(call):];start=at+len(new)
# Converge both initialization and peeled branches to the exact full-row scan.
marker='      // Store results using VSS sequencer.'
body=body.replace(marker,ann(active()+sizes()+[f'regs_match(E,{pix},c_offset,pooling_elements,vl,V,I)'],prefixheap()+['UIntArray::full(vmax.s,32,V)','UIntArray::full(vidx.s,32,I)','undef_data_at(&i_ptr,float*)','undef_data_at(&i_first,float*)','undef_data_at(&k,size_t)','undef_data_at(&current_idx,unsigned int)','undef_data_at(&id,float**)'],exist='(V : list Z) (I : list Z)')+'\n'+marker,1)

for isidx in [False,True]:
 name='index' if isidx else 'output';kind='UIntArray' if isidx else 'FloatArray'
 valfun='rv_vse_u32_list' if isidx else 'rv_vse_f32_list';reg='vidx' if isidx else 'vmax'
 pure=['pool_valid(E)','0<output_pixels','output_pixels<=env_pixels(E)','0<=c_offset','0<vl','c_offset+vl<=env_channels(E)',f'{name}=={name}_at(E,{pix})']
 ibuf='ibase' if isidx else 'obase';old='I' if isidx else 'O';ix=f'({name}_ix(E,{pix})+c_offset)';ptr=f'({name}+c_offset)'
 initial=f'{kind}::mixed_full(env_{ibuf}(E),Zlength(env_{old}(E)),prefix_{name}(E,{pix},c_offset))'
 frame=f'{"uint" if isidx else "float"}_window_frame(env_{ibuf}(E),Zlength(env_{old}(E)),prefix_{name}(E,{pix},c_offset),{ix},vl)'
 pre=imply(pure,[initial],pure+[f'{ptr}==env_{ibuf}(E)+4*{ix}',f'0<={ix}',f'{ix}+vl<=Zlength(env_{old}(E))'],[f'{kind}::undef_full({ptr},vl)',frame])
 value='I' if isidx else 'V'
 postpure=pure+[f'regs_match(E,{pix},c_offset,env_rows(E),vl,V,I)']
 registers='UIntArray::full(vmax.s,32,V) * UIntArray::full(vidx.s,32,I)'
 post='/*@ exists (V : list Z) (I : list Z), '+' && '.join(postpure)+' && '+f'{kind}::full({ptr},vl,{valfun}(vl,{value})) * {frame} * '+registers+' which implies exists (V : list Z) (I : list Z), '+' && '.join(postpure)+' && '+f'{kind}::mixed_full(env_{ibuf}(E),Zlength(env_{old}(E)),prefix_{name}(E,{pix},c_offset+vl)) * '+registers+' */'
 call=f'qcp_p_vse32_v_{"u32" if isidx else "f32"}m8({name} + c_offset, &{reg}, vl);'
 assert body.count(call)==1
 body=body.replace(call,pre+'\n'+call+'\n'+post,1)
outer=ann(common()+['vsl_ok(32,vf)'],arrays(f'completed_output(E,{pix})',f'completed_index(E,{pix})'),True)
body=body.replace('  } while (output_pixels != 0);','  } '+outer+' while (output_pixels != 0);',1)
# Token equality excludes only added annotations and the normal assert shim.
def tokens(t):return re.sub(r'\s+','',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
if tokens(body)!=tokens(src[src.index('void test_rvv('):]):raise RuntimeError('C body token mismatch')
unit='#include '+json.dumps(str(pkg/'contracts/rvv/rvv_contracts_vlen128.h'))+'\n'+head+body
unit=re.sub(r'\b32\b',str(cap),unit).replace('RvvStructs128','RvvStructs'+str(vlen)).replace('rvv_contracts_vlen128.h','rvv_contracts_vlen'+str(vlen)+'.h')
# Verify that capacity instantiation did not alter any C-body token.
if tokens(unit[unit.index('void test_rvv('):])!=tokens(src[src.index('void test_rvv('):]):raise RuntimeError('VLEN instantiation changed C body')
(r/(stem+'.c')).write_text(unit)
root=Path(json.loads((pkg/'ledger.json').read_text())['repo_root']);cmd=['prlimit','--as=34359738368','--','timeout','-k','10','180',str(root/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(r/(stem+'.i')),'--coq-output-dir='+str(r/(stem+'-out')),'--coq-logic-path='+logic,'-slp',str(a.forget_strategy),'ArrayForget','-slp',str(a.pointer_strategy),'PtrStrategy','-slp',str(a.neon_strategy),'neon_array']
p=subprocess.run([json.loads((pkg/'ledger.json').read_text())['preprocessor'],'-E','-P','-CC','-nostdinc',str(r/(stem+'.c')),'-o',str(r/(stem+'.i'))],capture_output=True)
if p.returncode:raise RuntimeError(p.stderr.decode(errors='replace'))
(r/('qcp-command-'+str(vlen)+'.json')).write_text(json.dumps(cmd,indent=2)+'\n')
p=subprocess.run(cmd,cwd=r,capture_output=True);(r/('qcp-'+str(vlen)+'.stdout')).write_bytes(p.stdout);(r/('qcp-'+str(vlen)+'.stderr')).write_bytes(p.stderr);print(p.returncode,p.stdout.decode(errors='replace')[-2200:],p.stderr.decode(errors='replace')[-2200:]);raise SystemExit(p.returncode)
