"""Annotation-only original IGEMM RVV frontend candidate (development)."""
import argparse,hashlib,json,pathlib,re,shutil,subprocess,sys,time
P=pathlib.Path(__file__).resolve().parents[1];sys.path.insert(0,str(P/'proof'))
from prepare_neon_units import tokens
from rvv_functional import erase_comments,closing

def annotate(s,cap,do_while_normalise=False):
 original=tokens(s);at=s.index('void test_rvv(');h,b=s[:at],s[at:]
 A=(P/'proof/templates/igemm-neon-functional.c').read_text();prefix=A[:A.index('void test_neon(')]
 h+='\n'+(P/'vendor/intrinsics-v1.6.6/neon/strategies/neon_array_def.h').read_text()
 h+='\n'+(P/'proof/strategies/memory_array_def.h').read_text()
 h+='\n'+'\n'.join(re.findall(r'/\*@.*?\*/',prefix,re.S))+'\n'
 contract=re.search(r'/\*@ With .*?\*/',A,re.S)[0]
 contract=contract.replace('Require ',f'(vf4:Z -> Z) Require vsl_ok({cap},vf4) && igemm_nan_free(N,KC/4,ZE,Entries,Refs,Blocks,W,lo,hi) && ',1)
 start=b.index('{');b=b[:start]+contract+'\n'+b[start:]
 h+='''
/*@ Import Coq Require Import RvvVector RvvOriginalVector IgemmConditions */
/*@ Extern Coq (Z::sub : Z -> Z -> Z) */
/*@ Extern Coq
 (igemm_nan_free : Z -> Z -> Z -> list Z -> list input_reference -> list input_block -> list fp32 -> fp32 -> fp32 -> Prop)
 (Z::min : Z -> Z -> Z)
 (fp32_zero : fp32)
 (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
 (rvv_acc_vec : Z -> Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list Z -> Prop)
 (rvv_result_vec : Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list Z -> fp32 -> fp32 -> Prop) */
'''
 b=re.sub(r'(__riscv_vsetvl_e32m4\([^;]*?\))\s*;',lambda m:m[1]+' /*@ where vf=vf4 */;',b)
 clean=erase_comments(b);edits=[];K='(KC/4)';E='(KS/8)';DEP=f'({E}*{K})';COL='(N-nc)';J=f'({E}-p)';F=f'flat_inputs(Blocks,Refs,{K})';ARR=f'cons({F},nil)';GROUPS=f'(((N+7)/8)*({DEP}+1))';packed=f'packed_heap(BW,N,{DEP},W,M)'
 pure=contract.split('Require ',1)[1].split(' && input_pool',1)[0];common=' && '.join(x.strip()for x in pure.split('&&')if x.strip()not in ['nc==N','w==BW','c==BC'])
 common+=f' && kc_elems=={K} && ks_groups=={E} && tile_stride==8*({DEP}+1) && vlmax_full=={cap}'
 ro=f'input_pool(Blocks) * PtrArray::full(BA,{E},Entries) * {packed} * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi)'
 const=f'UIntArray::full(vmax.s,{cap},rv_vfmv_v_f_list({cap},bits32(hi))) * UIntArray::full(vmin.s,{cap},rv_vfmv_v_f_list({cap},bits32(lo)))'
 out=lambda phi:f'out_state(1,BC,SC,N,{DEP},{ARR},W,lo,hi,{phi})'
 uni=lambda p:f'uniform({p})'
 outerpure=common+f' && 0<=nc && nc<=N && ig_cursor(N,{K},{E},BA,BW,BC,nc,a,w,c)'
 live=common+f' && 0<nc && nc<=N && {COL}%8==0 && c==BC+4*{COL} && w==BW+32*({DEP}+1)*({COL}/8)'
 loops=list(re.finditer(r'while\s*\(nc\s*(>=|>)\s*(32|16|0)\)\s*\{',clean));assert len(loops)==3
 audit=dict(outer_loops=0,entry_loops=0,depth_loops=0,weight_loads=0,scalar_reads=0,output_stores=0,entry_merge_asserts=0,entry_head_invariants=0)
 for number,lm in enumerate(loops):
  tcount=[4,2,1][number];openpos=clean.index('{',lm.start());end=closing(clean,openpos);section=clean[openpos:end];upper=['',' && nc<32',' && nc<16'][number]
  edits.append((lm.start(),lm.start(),'/*@ Inv '+outerpure+upper+' && '+ro+' * '+out(uni(COL))+' * '+const+' */\n'));audit['outer_loops']+=1
  inner_bounds=upper+([' && 32<=nc',' && 16<=nc',''][number])
  vp='vl==8'if number<2 else'vl==Z::min(nc,8)'
  regs=['vacc'+str(t)for t in range(tcount)]if number<2 else['vacc']
  exists=' '.join(f'(V{t}:list Z)'for t in range(tcount));regheap=' * '.join(f'UIntArray::full({r}.s,{cap},V{t})'for t,r in enumerate(regs))
  acc=lambda d:' && '.join(f'rvv_acc_vec(vl,N,{DEP},{d},{COL}+{8*t},{F},W,V{t})'for t in range(tcount))
  wp=lambda d:' && '.join(f'w{t}==BW+32*((({COL}/8+{t})*({DEP}+1))+1+{d})'for t in range(tcount))
  do=re.search(r'while\s*\(1\)\s*\{' if do_while_normalise else r'\bdo\s*\{',section);assert do;dop=openpos+section.index('{',do.start());doclose=closing(clean,dop)
  inv=f'exists {exists}, '+live+inner_bounds+f' && {vp} && 0<=p && p<={E} && ai==BA+8*{J} && '+wp(f'({J}*{K})')+' && '+acc(f'({J}*{K})')+' && '+ro+' * '+out(uni(COL))+' * '+const+' * '+regheap
  if do_while_normalise:
   edits.append((openpos+do.start(),openpos+do.start(),'/*@ Inv '+inv.replace(', ', ', p>0 && ',1)+' */\n'));audit['entry_head_invariants']+=1
  else:
   edits.append((doclose+1,doclose+1,'\n/*@ Inv '+inv+' */\n'))
   edits.append((dop+1,dop+1,'\n/*@ Assert '+inv.replace(', ', ', p>0 && ',1)+' */\n'));audit['entry_merge_asserts']+=1
  audit['entry_loops']+=1
  X=f'input_address(Blocks,Refs,{J})';L=f'input_window(Blocks,Refs,{K},{J})';IH=f'FloatArray::full({X},{K},{L})';IF=f'input_window_frame(Blocks,Refs,{K},{J})';mapfacts=f'Zlength(Refs)=={E} && input_mapping({K},ZE,OF,Entries,Refs,Blocks) && 0<={J} && {J}<{E}'
  # Borrow the pointer slot for the original load, then restore it before ai advances.
  slot=re.search(r'const float\* restrict a0 = \*ai;',section);assert slot;pos=openpos+slot.start();finish=openpos+slot.end();array=f'PtrArray::full(BA,{E},Entries)';one=f'store(ai,float*,Znth({J},Entries,0))';missing=f'PtrArray::missing_i(BA,{J},0,{E},Entries)';ptrfacts=f'0<={J} && {J}<{E} && ai==BA+8*{J}'
  edits.append((pos,finish,f'/*@ {ptrfacts} && {array} which implies {ptrfacts} && {one} * {missing} */\n'+b[pos:finish]+f'\n/*@ {ptrfacts} && {one} * {missing} which implies {ptrfacts} && {array} */'))
  iff=re.search(r'if\s*\(a0 != zero\)\s*\{',section);ifopen=openpos+section.index('{',iff.start());ifclose=closing(clean,ifopen)
  offset=re.search(r'a0 = \(const float\*\) \(\(uintptr_t\) a0 \+ a_offset\);',clean[ifopen:ifclose]);assert offset;openwindow=ifopen+offset.end();selected=f'a0==selected_address(Znth({J},Entries,0),ZE,OF)'
  edits.append((openwindow,openwindow,f'\n/*@ {mapfacts} && {selected} && input_pool(Blocks) which implies {mapfacts} && a0=={X} && {IH} * {IF} */\n'))
  edits.append((ifclose,ifclose,f'\n/*@ {mapfacts} && {IH} * {IF} which implies {mapfacts} && input_pool(Blocks) */\n'))
  q=f'(((uintptr_t)a0-{X})/4)';d=f'({J}*{K}+{q})';inputro=ro.replace('input_pool(Blocks)',IH+' * '+IF)
  for micro in re.finditer(r'while\s*\(a0 < (a_end_4|a_end)\)\s*\{',section):
   pos=openpos+micro.start();tail= micro[1]=='a_end';ends=f'a_end=={X}+KC'
   if number<2:ends+=f' && a_end_4=={X}+4*(kc_elems & ~((size_t)3))'
   inv=f'exists {exists}, '+live+inner_bounds+f' && {vp} && 0<p && p<={E} && ai==BA+8*({J}+1) && {ends} && {X}<=(uintptr_t)a0 && ((uintptr_t)a0-{X})%4==0 && 0<={q} && {q}<={K}'+(''if tail else f' && {q}%4==0')+' && '+wp(d)+' && '+acc(d)+' && '+inputro+' * '+out(uni(COL))+' * '+const+' * '+regheap
   edits.append((pos,pos,'/*@ Inv '+inv+' */\n'));audit['depth_loops']+=1
  # Do not equate an address to an expression containing that same address.
  for load in re.finditer(r'qcp_p_vle32_v_f32m4\(&([A-Za-z0-9_]+), ([^,;]+), vl\);',section):
   pos=openpos+load.start();finish=openpos+load.end();reg,ptr=load[1],load[2];tile=int(re.search(r'w([0-3])',ptr)[1]);panel=f'(({COL}/8+{tile})*({DEP}+1))'
   if pos<dop:g=panel
   else:g=f'(Z::sub((uintptr_t)({ptr}),BW)/32)'
   addr=f'(BW+32*{g})';m=f'Znth({g},M,0)';vals=f'sublist(8*{g},8*{g}+{m},W)';cells=f'FloatArray::full({addr},{m},{vals}) * FloatArray::undef_full({addr}+4*{m},8-{m})';frame=f'packed_except(BW,N,{DEP},W,M,{g})';facts=f'0<={g} && {g}<{GROUPS}'
   edits.append((pos,finish,f'/*@ {facts} && {packed} which implies {facts} && {cells} * {frame} */\n'+b[pos:finish-1]+f' /*@ where b={addr}, n={m}, L={vals} */;'+f'\n/*@ {facts} && {cells} * {frame} which implies {facts} && {packed} */'));audit['weight_loads']+=1
  # Preserve direct dereference versus subscript addresses in the scalar array view.
  # QCP lookup distinguishes a0 from pointer_offset(a0, 0).
  for read in re.finditer(r'(?:const )?float va[0-3]?\s*=[^;]+;|qcp_p_vfmacc_vf_f32m4\([^;]*\*a0[^;]*;',section):
   pos=openpos+read.start();finish=openpos+read.end();line=b[pos:finish];indices=re.findall(r'a0\[([0-3])\]',line)+(['0']if'*a0'in line else[]);assert indices
   cells=[];bounds=[]
   for idx in indices:
    ix=f'({q}+{idx})';address='a0'if '*a0'in line else f'a0+{idx}';cells.append(f'store({address},float,Znth({ix},{L},fp32_zero))');cells.append(f'FloatArray::missing_i({X},{ix},0,{K},{L})');bounds.append(f'0<={ix} && {ix}<{K} && ((uintptr_t)a0-{X})%4==0')
   if len(indices)>1:
    assert indices==['0','1','2','3']
    cells=[f'store(a0+{i},float,Znth({q}+{i},{L},fp32_zero))'for i in range(4)]
    cells+=[f'FloatArray::full({X},{q},sublist(0,{q},{L}))',f'FloatArray::full({X}+4*({q}+4),{K}-({q}+4),sublist({q}+4,{K},{L}))']
    bounds=[f'Zlength({L})=={K} && 0<={q} && {q}+4<={K} && ((uintptr_t)a0-{X})%4==0']
   facts=' && '.join(bounds);cell=' * '.join(cells)
   edits.append((pos,finish,f'/*@ {facts} && {IH} which implies {facts} && {cell} */\n'+line+f'\n/*@ {facts} && {cell} which implies {facts} && {IH} */'));audit['scalar_reads']+=1
  for sm in re.finditer(r'qcp_p_vse32_v_f32m4\(([^;]+), &([A-Za-z0-9_]+), vl\);',section):
   pos=openpos+sm.start();finish=openpos+sm.end();t=regs.index(sm[2]);off=f'({COL}+{8*t})';phi=uni(off);nphi=f'advance({phi},0,{off}+vl)';addr=f'(BC+4*{off})';ar=f'UIntArray::full({sm[2]}.s,{cap},V)';obs=f'rvv_result_vec(vl,N,{DEP},{off},{F},W,V,lo,hi)';facts=f'0<=vl && vl<=8 && 0<={off} && {off}+vl<=N && (uintptr_t)({sm[1]})=={addr}';frame=f'out_frame(1,BC,SC,N,{DEP},{ARR},W,lo,hi,{phi},0,{off},vl)'
   # Match the stored address existentially; prove its canonical offset separately.
   pre=f'/*@ exists (V:list Z), {facts} && {obs} && {out(phi)} * {ar} which implies exists (V:list Z), {facts} && {obs} && FloatArray::undef_full({addr},vl) * {frame} * {ar} */\n';post=f'\n/*@ exists (V:list Z) (D:Z), D-{addr}==0 && {facts} && {obs} && FloatArray::full(D,vl,rv_vse_f32_list(vl,V)) * {frame} * {ar} which implies {facts} && {out(nphi)} * (exists (V:list Z), {obs} && {ar}) */\n/*@ 0<=vl && 0<={off} && {off}+vl<=N && {out(nphi)} which implies {out(uni(off+"+vl"))} */'
   edits.append((pos,finish,pre+b[pos:finish]+post));audit['output_stores']+=1
 start=clean.index('{');end=closing(clean,start);edits.append((start+1,start+1,f'\n/*@ 0<=N && output_rows(1,BC,SC,N) which implies {out(uni("0"))} */\n'));edits.append((end,end,f'\n/*@ {out(uni("N"))} which implies output_done(1,BC,SC,N,{DEP},{ARR},W,lo,hi) */\n'))
 for x,y,replacement in sorted(edits,reverse=True):b=b[:x]+replacement+b[y:]
 result=h+b;assert tokens(result)==original;return result,audit

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--do-while-normalise',action='store_true');ap.add_argument('--run-dir',type=pathlib.Path,required=True);ap.add_argument('--vlen',type=int,choices=[128,256,512],default=128);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--execute',action='store_true');ap.add_argument('--seconds',type=int,default=120);ap.add_argument('--memory-gib',type=int,choices=[64],default=64);ap.add_argument('--supervisor-long',action='store_true');ap.add_argument('--lowering-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32 and 0<a.seconds<=86400 and (a.seconds<=7000 or a.supervisor_long)
 D=a.run_dir.resolve();D.mkdir(exist_ok=False);lib=P/'vendor/intrinsics-v1.6.6';lower=a.lowering_dir.resolve();info=json.loads((lower/'status.json').read_text())['kernels']['f32-igemm-minmax.Bopt-rvv'];src=lower/info['output'];assert hashlib.sha256(src.read_bytes()).hexdigest()==info['lowered_sha256'];shim=D/'shim';shim.mkdir();shutil.copyfile(src,shim/'kernel.c')
 (shim/'qcp_rvv_ptr_ops.h').write_text('#include "'+str(lib/f'rvv/rvv_contracts_vlen{a.vlen}.h')+'"\n');(shim/'riscv_vector.h').write_text('');(shim/'stdint.h').write_text('typedef unsigned long long uintptr_t;\n');(shim/'stddef.h').write_text('#define NULL ((void*)0)\n');(shim/'assert.h').write_text('void qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;\n#define assert(x) qcp_assert(x)\n')
 (D/'input.c').write_text('struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };\n#include "'+str(shim/'kernel.c')+'"\n');cpp=['gcc','-E','-P','-CC','-nostdinc','-I'+str(shim),str(D/'input.c'),'-o',str(D/'preprocessed.c')];r=subprocess.run(cpp,capture_output=True,text=True,timeout=30);assert r.returncode==0,r.stderr
 assert bool(info.get('do_while_normalise',False))==a.do_while_normalise
 s,audit=annotate((D/'preprocessed.c').read_text(),a.vlen//8,a.do_while_normalise);(D/'unit.c').write_text(s)
 if a.do_while_normalise:
  expected=json.loads((P/'proof/r58-generation-targets.json').read_text())['targets'][str(a.vlen)];assert hashlib.sha256((D/'unit.c').read_bytes()).hexdigest()==expected['unit_sha256']and info['lowered_sha256']==expected['source_lowered_sha256']
 for src,target in [(P/'proof/strategies',D/'strategies'),(lib/'neon/strategies',D/'neon-strategies')]:
  target.mkdir()
  for f in src.iterdir():
   if f.suffix in ['.h','.strategies']:shutil.copyfile(f,target/f.name)
 env=json.loads((P/'environment.json').read_text());cmd=['/usr/bin/time','-v','/usr/bin/prlimit','--as='+str(a.memory_gib*1024**3),'--','/usr/bin/timeout','--kill-after=10',str(a.seconds),env['env_exec'],'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096','--input-file='+str(D/'unit.c'),'--coq-output-dir='+str(D/'goal'),'--coq-logic-path=C03IgemmRvv'+str(a.vlen),'-slp',str(D/'strategies'),'C03Memory','-slp',str(D/'neon-strategies'),'neon_array'];st=dict(argv=[sys.executable,*sys.argv],cwd=str(pathlib.Path.cwd()),jobs=32,rc=3,partial=True,formal_complete=False,audit=audit,C_tokens_unchanged=True,unit_sha256=hashlib.sha256((D/'unit.c').read_bytes()).hexdigest(),source_lowered_sha256=info['lowered_sha256'],do_while_normalise=a.do_while_normalise,lowering_tool=info.get('tool'),cpp_argv=cpp,qcp_argv=cmd,qcp_executed=False);(D/'prepared-status.json').write_text(json.dumps(st,indent=2)+'\n')
 if not a.execute:print(audit);return 3
 t=time.monotonic();st.update(qcp_executed=True,running=True);(D/'execution-status.json').write_text(json.dumps(st,indent=2)+'\n')
 try:
  with (D/'qcp.stdout').open('w')as out,(D/'qcp.stderr').open('w')as err:
   r=subprocess.run(cmd,stdout=out,stderr=err,timeout=a.seconds+30)
  st['qcp_rc']=r.returncode
 except subprocess.TimeoutExpired:st['qcp_rc']=124
 finally:
  st.update(seconds=time.monotonic()-t,running=False,generation_complete=st.get('qcp_rc')==0,rc=3 if st.get('qcp_rc')==0 else 1);(D/'generation-status.json').write_text(json.dumps(st,indent=2)+'\n')
 print('qcp_rc',st.get('qcp_rc'),'seconds',st['seconds']);return st['rc']
if __name__=='__main__':sys.exit(main())
