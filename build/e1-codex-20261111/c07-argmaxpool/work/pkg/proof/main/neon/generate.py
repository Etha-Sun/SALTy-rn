from pathlib import Path
import json,re,subprocess
import argparse
p=argparse.ArgumentParser()
for name in ['source','out-dir','forget-strategy','pointer-strategy','neon-strategy','v8-strategy']:p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args();pkg=Path(__file__).resolve().parents[3];r=a.out_dir.resolve();r.mkdir(parents=True,exist_ok=True)
root=Path(json.loads((pkg/'ledger.json').read_text())['repo_root'])
src=a.source.read_text();raw=src[src.index('void test_neon('):];body=raw
head=(pkg/'proof/main/neon/model.h').read_text()
head+='''/*@ Extern Coq (a_row : PoolEnv -> Z -> Z -> Z) (a_rows : PoolEnv -> Z -> Z)
 (a_output : PoolEnv -> Z -> Z -> Z -> list (option fp32)) (a_index : PoolEnv -> Z -> Z -> Z -> list (option Z))
 (a_loop_output : PoolEnv -> Z -> Z -> list (option fp32)) (a_loop_index : PoolEnv -> Z -> Z -> list (option Z))
 (a_counter_ok : PoolEnv -> Z -> list Z -> Prop) (a_prev_ptr : Z -> Z -> Z)
 (a_regs : PoolEnv -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
 (a_rep : Z -> list Z) (a_v8_store : Z -> Z -> Z -> Assertion)
 (a_tail2 : Z -> Z) (a_half : list Z -> Z -> list Z) */
/*@ include strategies "a_v8.strategies" */
'''
pix='(env_pixels(E)-output_pixels)';bb='(pooling_elements-k)';done='(channels-c)'
def arrays(O,I):return ['FloatArray::mixed_full(env_fbase(E),Zlength(env_F(E)),env_F(E))','PtrArray::full(env_pbase(E),Zlength(env_P(E)),env_P(E))',f'FloatArray::mixed_full(env_obase(E),Zlength(env_O(E)),{O})',f'UIntArray::mixed_full(env_ibase(E),Zlength(env_I(E)),{I})']
def heap(d):return arrays(f'a_output(E,{pix},{bb},{d})',f'a_index(E,{pix},{bb},{d})')
def vc(name,n,value=None):return f'UIntArray::'+('undef_full'if value is None else'full')+f'({name}.s,{n}'+(''if value is None else','+value)+')'
def common():return ['pool_valid(E)','0<pooling_elements','0<channels','pooling_elements==env_rows(E)','channels==env_channels(E)','input_pixel_stride==env_stride(E)','input_increment==env_input_inc(E)','output_increment==env_output_inc(E)','index_increment==env_index_inc(E)','0<=output_pixels','output_pixels<=env_pixels(E)',f'input==table_at(E,{pix})',f'input_offset==offset_at(E,{pix})',f'output==output_at(E,{pix})',f'index==index_at(E,{pix})']
def passpure():return common()+['0<output_pixels','0<k','k<=pooling_elements']
def ann(p,h,exist='',inv=False):return '/*@ '+('Inv Assert 'if inv else'Assert ')+('exists '+exist+', 'if exist else'')+' && '.join(p)+' && '+' * '.join(h)+' */'
def imply(lp,lh,rp,rh,ex=''):
 q=('exists '+ex+', 'if ex else'');return '/*@ '+q+' && '.join(lp)+' && '+' * '.join(lh)+' which implies '+q+' && '.join(rp)+' && '+' * '.join(rh)+' */'
basevec=[vc('v1',4,'a_rep(1)')]
params='output_pixels pooling_elements channels input input_offset input_pixel_stride output index input_increment output_increment index_increment'.split();fields='pixels rows channels input offset stride output index input_inc output_inc index_inc'.split()
req=['pool_valid(E)','0<output_pixels','0<pooling_elements','0<channels']+[f'{a}==env_{b}(E)'for a,b in zip(params,fields)]
contract='/*@ With (E : PoolEnv) Require '+' && '.join(req)+' && '+' * '.join(arrays('env_O(E)','env_I(E)'))+' Ensure '+' * '.join(arrays('completed_output(E,env_pixels(E))','completed_index(E,env_pixels(E))'))+' */'
body=body.replace(')\n{',')\n'+contract+'\n{',1)
loopheap=arrays(f'a_loop_output(E,{pix},k)',f'a_loop_index(E,{pix},k)')+basevec+[vc('vidx0',4,'V0'),vc('vidx8',4)]
loopP=common()+['0<output_pixels','0<=k','k<=pooling_elements',f'id==env_pbase(E)+8*(table_ix(E,{pix})+{bb})',f'ab==a_prev_ptr({bb},output)',f'ib==a_prev_ptr({bb},index)','a_counter_ok(E,k,V0)']
body=body.replace('    for (; k > 0;',ann(loopP,loopheap,'(V0 : list Z)',True)+'\n    for (; k > 0;',1)
# Exact table reads, including all fallback cases; each read returns its table cell.
def table_annotations(row):
 ix=f'(table_ix(E,{pix})+{row})';addr=f'(env_pbase(E)+8*{ix})';p=['pool_valid(E)','0<output_pixels','output_pixels<=env_pixels(E)',f'0<={row}',f'{row}<env_rows(E)',f'id=={addr}'];full='PtrArray::full(env_pbase(E),Zlength(env_P(E)),env_P(E))';missing=f'PtrArray::missing_i(env_pbase(E),{ix},0,Zlength(env_P(E)),env_P(E))';store=f'data_at(id,float*,row_ptr(E,{pix},{row}))'
 pre=imply(p,[full],p+[f'0<={ix}',f'{ix}<Zlength(env_P(E))'],[missing,store]);postp=p[:-1]+[f'id=={addr}+8'];post=imply(postp,[missing,f'data_at({addr},float*,row_ptr(E,{pix},{row}))'],postp,[full]);return pre,post
for j in range(9):
 needle=('const float* i0 = *id; id += 1;'if j==0 else f'i{j} = *id; id += 1;');p1,p2=table_annotations(f'({bb}+{j})');body=body.replace(needle,p1+'\n'+needle+'\n'+p2,1)
 marker=(f'      const float* i{j+1};'if j<8 else '      i0 = (const float*)')
 ptrs=[f'i{t}==row_ptr(E,{pix},a_row(E,{bb},{t}))'for t in range(j+1)]
 cut=ann(passpure()+[f'id==env_pbase(E)+8*(table_ix(E,{pix})+{bb}+a_min(k,{j+1}))',f'ab==a_prev_ptr({bb},output)',f'ib==a_prev_ptr({bb},index)','a_counter_ok(E,k,V0)']+ptrs,loopheap,'(V0 : list Z)')
 body=body.replace(marker,cut+'\n'+marker,1)
# The QCP spelling of minimum is an explicitly declared ordinary Coq function.
head+='/*@ Extern Coq (a_min : Z -> Z -> Z) */\n'
common_id=f'id==env_pbase(E)+8*(table_ix(E,{pix})+{bb}+a_min(k,9))'
body=body.replace('      float* o = output;',ann(passpure()+[common_id,f'ab==a_prev_ptr({bb},output)',f'ib==a_prev_ptr({bb},index)']+[f'i{j}==row_at(E,{pix},a_row(E,{bb},{j}))'for j in range(9)],heap('0')+basevec+[vc('vidx0',4,f'a_rep({bb})'),vc('vidx8',4)])+'\n      float* o = output;',1)
def channel_pure(inp,prev,op=done):
 return passpure()+[common_id,'0<=c','c<=channels',f'o==output_at(E,{pix})+4*({op})',f'i==index_at(E,{pix})+4*({op})',f'ab==a_prev_ptr({bb},output_at(E,{pix})+4*({prev}))',f'ib==a_prev_ptr({bb},index_at(E,{pix})+4*({prev}))']+[f'i{j}==row_at(E,{pix},a_row(E,{bb},{j}))+4*({inp})'for j in range(9)]
outervec=basevec+[vc('vidx0',4,f'a_rep({bb})'),f'a_v8_store({bb},{done},vidx8.s)']
body=body.replace('      for (; c >= 4;',ann(channel_pure(done,done),heap(done)+outervec,inv=True)+'\n      for (; c >= 4;',1)
# Every four-lane input load is bound to the same global option-cell snapshot.
for j in range(9):
 call=f'qcpo_vld1q_f32(&vi{j}, i{j});';where=f' /*@ where base=env_fbase(E),n=Zlength(env_F(E)),idx=row_ix(E,{pix},a_row(E,{bb},{j}))+{done},S=env_F(E) */'
 assert body.count(call)==2
 body=body.replace(call,call[:-1]+where+';')
# Relate only the active lanes.  The shared mixed relation retains every known cell.
existx=' '.join(f'(X{j} : list Z)'for j in range(9));xheaps=[vc(f'vi{j}',4,f'X{j}')for j in range(9)]
for bulk in [True,False]:
 start=body.index('      for (; c >= 4;'if bulk else '      if (c != 0) {');end=body.index('      if (c != 0) {',start+10)if bulk else body.index('      qcpo_vaddq_u32(&vidx0',start)
 part=body[start:end];active='4'if bulk else'c';inp=f'({done}+4)'if bulk else done;prev=f'({done}+4)'if bulk else done
 xp=[f'row_match(E,{pix},a_row(E,{bb},{j}),{done},{active},X{j})'for j in range(9)]
 lp=channel_pure(inp,done)+(['4<=c']if bulk else['0<c','c<4'])+xp
 part=part.replace('        float32x4_t vmax;',ann(lp,heap(done)+outervec+xheaps,existx)+'\n        float32x4_t vmax;',1)
 # Loads of the previous pass use the output/index option snapshots, including holes.
 for kind,reg,ptr,bname,sname,ixfun in [('f32','vmax','ab','obase','a_output','output_ix'),('u32','vidx','ib','ibase','a_index','index_ix')]:
  call=f'qcpo_vld1q_{kind}(&{reg}, {ptr});';where=f' /*@ where base=env_{bname}(E),n=Zlength(env_{"O"if kind=="f32"else"I"}(E)),idx={ixfun}(E,{pix})+{done},S={sname}(E,{pix},{bb},{done}) */'
  assert call in part;part=part.replace(call,call[:-1]+where+';',1)
 seedp=channel_pure(inp,prev)+(['4<=c']if bulk else['0<c','c<4'])+xp+[f'a_regs(E,{pix},{bb},{done},1,{active},V,I)']
 seedh=heap(done)+outervec+xheaps+[vc('vmax',4,'V'),vc('vidx',4,'I')]
 part=part.replace('        uint32x4_t vm1;',ann(seedp,seedh,existx+' (V : list Z) (I : list Z)')+'\n        uint32x4_t vm1;',1)
 body=body[:start]+part+body[end:]
# Stores each establish the semantic prefix immediately; registers stay related.
def store_annotations(index,offset,n,active,regexpr,bytes_view=False):
 name='index'if index else'output';kind='UIntArray'if index else'FloatArray';frame='uint_window_frame'if index else'float_window_frame';ib='ibase'if index else'obase';old='I'if index else'O';func='a_index'if index else'a_output';ptr='i'if index else'o';ix=f'({name}_ix(E,{pix})+({offset}))';state=f'{func}(E,{pix},{bb},{offset})'
 pp=passpure()+[f'0<=({offset})',f'0<={n}',f'({offset})+{n}<=channels',f'{ptr}=={name}_at(E,{pix})+4*({offset})',f'a_regs(E,{pix},{bb},{done},9,{active},V,I)']
 rh=[vc('vmax',4,'V'),vc('vidx',4,'I')]
 if regexpr in ['low','half']:
  half=(f'n_vget_low_f32(V)'if regexpr=='low'else'a_half(V,c)');ihalf=(f'n_vget_low_u32(I)'if regexpr=='low'else'a_half(I,c)');rh +=[vc('vmax_lo',2,half),vc('vidx_lo',2,ihalf)]
 fr=f'{frame}(env_{ib}(E),Zlength(env_{old}(E)),{state},{ix},{n})'
 full=f'{kind}::mixed_full(env_{ib}(E),Zlength(env_{old}(E)),{state})'
 local=(f'UCharArray::undef_full({ptr},4)'if bytes_view else f'{kind}::undef_full({ptr},{n})')
 pre=imply(pp,[full]+rh,pp+[f'{ptr}==env_{ib}(E)+4*{ix}',f'0<={ix}',f'{ix}+{n}<=Zlength(env_{old}(E))'],[local,fr]+rh,'(V : list Z) (I : list Z)')
 reg='I'if index else'V';fn=('n_vst1q_u32'if index else'n_vst1q_f32')if regexpr=='full'else(('n_vst1_u32'if index else'n_vst1_f32')if regexpr=='low'else('n_vst1_lane_u32'if index else'n_vst1_lane_f32'))
 value=reg if regexpr=='full'else(ihalf if index else half);stored=f'{fn}({value}'+(',0)'if regexpr=='half'else')')
 outputmem=(f'UCharArray::full({ptr},4,{stored}) * UCharArray::undef_full({name}_at(E,{pix})+4*({offset})+4,0)'if bytes_view else f'{kind}::full({ptr},{n},{stored}) * {kind}::undef_full({name}_at(E,{pix})+4*(({offset})+{n}),0)')
 result=f'{kind}::mixed_full(env_{ib}(E),Zlength(env_{old}(E)),{func}(E,{pix},{bb},({offset})+{n}))'
 post=imply(pp,[outputmem,fr]+rh,pp,[result]+rh,'(V : list Z) (I : list Z)')
 return pre,post
for index in [False,True]:
 reg='vidx'if index else'vmax';name='i'if index else'o';kind='u32'if index else'f32'
 call=f'qcpo_vst1q_{kind}({name}, &{reg});';pre,post=store_annotations(index,done,'4','4','full');body=body.replace(call,pre+'\n'+call[:-1]+' /*@ where m=4 */;\n'+post,1)
 call=f'qcpo_vst1_{kind}({name}, &{reg}_lo);';pre,post=store_annotations(index,done,'2','c','low');body=body.replace(call,pre+'\n'+call[:-1]+' /*@ where m=2 */;\n'+post,1)
 call=f'qcpo_vst1_lane_{kind}({name}, &{reg}_lo, 0);';pre,post=store_annotations(index,f'({done}+a_tail2(c))','1','c','half',index);body=body.replace(call,pre+'\n'+call[:-1]+f' /*@ where m={4 if index else 1} */;\n'+post,1)
# Before the one-lane tail store, reconcile low/high extraction through c's bit 1.
marker='        if (c & 1) {'
pt=channel_pure(done,done,f'({done}+a_tail2(c))')+['0<c','c<4',f'a_regs(E,{pix},{bb},{done},9,c,V,I)']
tailh=heap(f'({done}+a_tail2(c))')+basevec+[vc('vidx0',4,f'a_rep({bb})'),vc('vidx8',4,f'a_rep({bb}+8)'),vc('vmax',4,'V'),vc('vidx',4,'I'),vc('vmax_lo',2,'a_half(V,c)'),vc('vidx_lo',2,'a_half(I,c)')]
# All remaining tail-local arrays keep storage until their C scope closes.
tailh +=[vc(f'vi{j}',4)for j in range(9)]+[vc(f'vm{j}',4)for j in range(1,9)]+[vc(f'vidx{j}',4)for j in range(1,8)]
body=body.replace(marker,ann(pt,tailh,'(V : list Z) (I : list Z)')+'\n'+marker,1)
endh=heap('channels')+basevec+[vc('vidx0',4,f'a_rep({bb})'),vc('vidx8',4,f'a_rep({bb}+8)')]+[f'undef_data_at(&i{j},float*)'for j in range(9)]+['undef_data_at(&o,float*)','undef_data_at(&i,uint32_t*)','undef_data_at(&c,size_t)','undef_data_at(&ab,float*)','undef_data_at(&ib,uint32_t*)']
body=body.replace('      qcpo_vaddq_u32(&vidx0',ann(passpure()+[common_id],endh)+'\n      qcpo_vaddq_u32(&vidx0',1)
outer=ann(common(),arrays(f'completed_output(E,{pix})',f'completed_index(E,{pix})')+basevec,inv=True)
body=body.replace('  } while (output_pixels != 0);','  } '+outer+' while (output_pixels != 0);',1)
def tokens(t):return re.sub(r'\s+','',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
if tokens(body)!=tokens(raw):raise RuntimeError('NEON body token preservation failed')
unit='#include '+json.dumps(str(pkg/'contracts/neon/neon_contracts.h'))+'\n'+head+body
(r/'neon.c').write_text(unit)
cpp=[json.loads((pkg/'ledger.json').read_text())['preprocessor'],'-E','-P','-CC','-nostdinc',str(r/'neon.c'),'-o',str(r/'neon.i')];p=subprocess.run(cpp,capture_output=True);assert p.returncode==0,p.stderr
cmd=['prlimit','--as=34359738368','--','timeout','-k','10','600',str(root/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(r/'neon.i'),'--coq-output-dir='+str(r/'neon-out'),'--coq-logic-path=MainNeon','-slp',str(a.forget_strategy),'ArrayForget','-slp',str(a.pointer_strategy),'PtrStrategy','-slp',str(a.neon_strategy),'neon_array','-slp',str(a.v8_strategy),'NeonV8']
(r/'qcp-command.json').write_text(json.dumps(cmd,indent=2)+'\n');p=subprocess.run(cmd,cwd=r,capture_output=True);(r/'qcp.stdout').write_bytes(p.stdout);(r/'qcp.stderr').write_bytes(p.stderr);print('QCP',p.returncode,p.stderr.decode(errors='replace')[-2000:]);raise SystemExit(p.returncode)
