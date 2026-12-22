#!/usr/bin/env python3
"""Fresh E1 f32-vsqrt replay. No cached proof or admitted stub is accepted."""
import argparse,concurrent.futures,hashlib,json,os,re,resource,shutil,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
from contract_gate import check_library,check_caller
PKG=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def root_path():
 if os.environ.get('VEKTO_REPO_ROOT'):return Path(os.environ['VEKTO_REPO_ROOT']).resolve()
 for p in PKG.parents:
  if(p/'.local/qcp/runtime/coq-flags.json').is_file():return p
 raise RuntimeError('Set VEKTO_REPO_ROOT or pass --repo-root to locate the configured toolchain.')
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--repo-root',type=Path);p.add_argument('--arm-root',type=Path,default=Path('/scratch/meridian/88/tools/armtools'));p.add_argument('--qemu72-dir',type=Path,default=Path('/scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/qemu-7.2'));p.add_argument('--development',action='store_true');p.add_argument('--models-only',action='store_true');p.add_argument('--frontends-only',action='store_true');a=p.parse_args()
assert a.jobs==(8 if a.development else 32)
ROOT=a.repo_root.resolve() if a.repo_root else root_path();ARM=a.arm_root.resolve();Q72=a.qemu72_dir.resolve();rd=a.run_dir.resolve()
assert not rd.exists() or not any(rd.iterdir()),'run directory must be empty'
rd.mkdir(parents=True,exist_ok=True)
LIB=PKG/'deps/intrinsics-v1.7.4';TOOL=PKG/'tools-vendor';ENV=ROOT/'.local/qcp/env-exec.sh'
# nanfree/a13 relocation: zig + QEMU 11.1.3 live in ARM (armtools), QEMU 7.2 static binaries in Q72 (shared, hash-pinned in ledger).
# The tools and rvv_ptr_lower look for them under a repo-relative path, so give them a symlink root (SH).
SH=rd/'toolroot';TL=SH/'research/sol-pipeline-comparison-20261030/tools';TL.mkdir(parents=True)
for _n in ['ziglang','qemu-11.1.3-dl']:(TL/_n).symlink_to(ARM/_n)
for _n in ['qemu-aarch64-static','qemu-riscv64-static']:(TL/_n).symlink_to(Q72/_n)
(SH/'benchmark').mkdir();(SH/'benchmark/XNNPACK').symlink_to(PKG/'deps/xnnpack-867d5a34')  # XNNPACK 867d5a34 header subset (src/xnnpack, include), `git archive` of the pinned commit; files pinned in ledger package_sha256
env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1",RVV_PTR_LOWER_REPO=str(SH),VEKTO_REPO_ROOT=str(ROOT),VEKTO_JOBS=str(a.jobs),VEKTO_QCP_HOME=str(ROOT/'.local/qcp'),VEKTO_ISA_TOOLS=str(TL),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
allowed={l.split('#')[0].strip() for l in (PKG/'deps/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if l.split('#')[0].strip()}
start=time.monotonic();status=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,passed=False,partial=True,whole_kernel_verified=False,rc=3,commands=[],gates={})
def save():
 status['seconds']=time.monotonic()-start;status['maxrss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
 (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
def run(label,argv,seconds=600,memory=34359738368,expected=0):
 cmd=['timeout',str(seconds),'prlimit','--as='+str(memory),'--',*map(str,argv)]
 cwd=rd/'process-cwd'/label;cwd.mkdir(parents=True,exist_ok=True);t=time.monotonic()
 r=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True)
 (rd/(label+'.log')).write_text(r.stdout+r.stderr)
 status['commands'].append(dict(label=label,argv=cmd,cwd=str(cwd),rc=r.returncode,seconds=time.monotonic()-t,timeout_seconds=seconds,memory_bytes=memory))
 if expected is not None and r.returncode!=expected:raise RuntimeError(f'{label}: rc={r.returncode}; see {rd/(label+".log")}')
 return r
base=[]
for n in ['VektoRvv','NeonLib','C24','C19Strategies','NeonStrategies']:
 d=rd/'coq'/n;d.mkdir(parents=True);base+=['-Q',str(d),n]
def coq(label,file,extra=()):return run(label,[ENV,*flags,*base,*extra,file])
def audit(label,files,constants,extra=()):
 path=rd/(label.replace('-','_')+'.v');path.write_text('Require '+' '.join(files)+'.\n'+'\n'.join('Print Assumptions '+c+'.' for c in constants)+'\n')
 r=coq(label,path,extra);names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',r.stdout+r.stderr,re.M))-{'Axioms'}
 assert not names-allowed,(label,sorted(names-allowed))
 assert r.stdout.count('Axioms:')+r.stdout.count('Closed under the global context')==len(constants),(label,'assumption block count')
def pool(fn,items):
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as ex:return list(ex.map(fn,items))
def cpp(label,source,target,extra=()):run(label,['gcc','-E','-P','-CC','-nostdinc',*extra,source,'-o',target])
def unit(label,source,ns,strategies):
 out=rd/label;out.mkdir(exist_ok=True);flat=out/'flat.c';cpp(label+'-cpp',source,flat)
 argv=[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(flat),'--coq-output-dir='+str(out/'qcp'),'--coq-logic-path='+ns]
 for path,namespace in strategies:argv+=['-slp',str(path),namespace]
 run(label+'-qcp',argv,seconds=600,memory=68719476736)
 scan=run(label+'-b1',['python3',PKG/'tools/scan_goal.py',out/'qcp/flat_goal.v'])
 assert '0 VCs with duplicate-address LHS' in scan.stdout,(label,'B1')
 return out
strategies=[(PKG/'proof/strategies','C19Strategies')]
def prove(label,ns,extra,kind,vlen=128):
 if a.frontends_only:
  print(label,'frontend done; proofs skipped (development)',flush=True);return
 out=rd/label;goal=(out/'qcp/flat_goal.v').read_text();stub=(out/'qcp/flat_proof_auto.v').read_text();pre=stub[:stub.index('Lemma ')]
 names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M);assert names and len(names)==len(set(names))
 assert len(names)=={'neon':51,'rvv':41,'spec':8}[kind],(label,'VC coverage')
 vcns='C24VC_'+label;vdir=out/'vcs';vdir.mkdir();ex=[*extra,'-Q',str(vdir),vcns]
 coq(label+'-goal',out/'qcp/flat_goal.v',extra)
 def one(item):
  i,name=item;body=(PKG/'proof/manual'/(name+'.v.inc')).read_text().replace('@M@',str(vlen//4));assert 'Admitted'not in body and not re.search(r'\btimeout\s+\d',body)
  path=vdir/f'VC{i:03}.v';imports='From C24 Require Import Model Blocks MemoryExtra NeonLane Observation Numeric.\n'
  if kind=='rvv':imports+=f'From C24Layout{vlen} Require Import Layout.\n'
  path.write_text(pre+imports+f'Lemma proof_of_{name} : {name}.\n'+body)
  coq(label+'-'+path.stem,path,ex);return path.stem,name
 results=pool(one,list(enumerate(names)))
 final=vdir/'Final.v';sources=' '.join(m for m,n in results)
 text=f'From {ns} Require Import flat_goal.\nFrom {vcns} Require Import {sources}.\nModule Checked : VC_Correct.\nInclude C19Strategies.c19_array_strategy_proof.\n'
 if kind=='neon':text+='Include NeonStrategies.neon_array_strategy_proof.\n'
 
 text+='\n'.join('Include '+m+'.' for m,n in results)+'\nEnd Checked.\n';final.write_text(text)
 coq(label+'-Final',final,ex)
 audit(label+'-assumptions',[vcns+'.Final'],[vcns+'.Final.Checked.proof_of_'+n for m,n in results],ex)
 status['gates'][label+'_complete_body']=dict(obligations=len(names),vc_correct=True,assumptions_allowlisted=True)
 save();print(label,len(names),'body obligations closed',flush=True)
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 for rel,digest in ledger['package_sha256'].items():assert sha(PKG/rel)==digest,rel
 for rel,digest in ledger['external_tools_sha256'].items():assert sha(ROOT/rel)==digest,rel
 for rel,digest in ledger['armtools_sha256'].items():assert sha(ARM/rel)==digest,rel
 for rel,digest in ledger['qemu72_sha256'].items():
  if a.development and not(Q72/rel).exists():print('DEV ONLY: QEMU 7.2 binary absent',rel,flush=True);continue
  assert sha(Q72/rel)==digest,rel
 for name,digest in ledger['system_tools_sha256'].items():assert sha(shutil.which(name))==digest,name
 for source in (PKG/'proof').rglob('*.v*'):
  if source.suffix in ('.v','.inc'):
   assert not re.search(r'\b(?:Admitted|Axiom|Parameter|Abort)\b|\btimeout\s+\d',source.read_text()),source
 status['gates']['identity']=True
 for n in ['RvvModel','RvvNan']:shutil.copyfile(LIB/f'rvv/{n}.v',rd/f'coq/VektoRvv/{n}.v')
 for n in ['NeonLib','NeonLibFacts']:shutil.copyfile(LIB/f'neon/{n}.v',rd/f'coq/NeonLib/{n}.v')
 for src in(PKG/'proof/coq').glob('*.v'):shutil.copyfile(src,rd/'coq/C24'/src.name)
 pool(lambda x:coq('lib-'+x[0],rd/x[1]),[('RvvModel','coq/VektoRvv/RvvModel.v'),('NeonLib','coq/NeonLib/NeonLib.v')])
 pool(lambda x:coq('lib-'+x[0],rd/x[1]),[('RvvNan','coq/VektoRvv/RvvNan.v'),('NeonLibFacts','coq/NeonLib/NeonLibFacts.v')])
 for layer in [['Model','Numeric','Counterexample'],['Blocks','Observation','NeonLane'],['Witness','MemoryExtra']]:pool(lambda n:coq('model-'+n,rd/f'coq/C24/{n}.v'),layer)
 audit('numerical-assumptions',['C24.Model','C24.Numeric','C24.Blocks','C24.NeonLane','C24.Observation','C24.Witness','C24.Counterexample'],
       ['C24.Numeric.sqrt_neg_nonzero_nan','C24.Numeric.nl_fsqrt_range','C24.Numeric.nl_fsqrt_rv','C24.Blocks.rvv_sqrt_block',
        'C24.NeonLane.active_lane','C24.NeonLane.append_neon','C24.Observation.related_outputs',
        'C24.Witness.spec_witness','C24.Counterexample.original_nan_lane_difference'])
 status['gates']['numeric_and_witness']=True
 if a.models_only:
  save();print('Model stage complete; full gate remains pending.',flush=True);sys.exit(3)
 for stem,where,namespace in [('c19_array',PKG/'proof/strategies','C19Strategies'),('neon_array',LIB/'neon/strategies','NeonStrategies')]:
  out=rd/'coq'/namespace
  run('generate-'+stem,[ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(where/(stem+'.strategies')),'--coq-output-dir='+str(out),'--coq-logic-path='+namespace],memory=68719476736)
  src=where/(stem+'_strategy_proof.v') if stem=='neon_array' else PKG/'proof/coq/Strategies'/(stem+'_strategy_proof.v')
  (out/(stem+'_strategy_proof.v')).write_text(src.read_text().replace('From neon_array Require Import','From NeonStrategies Require Import'))
  for end in ['goal','proof']:coq(stem+'-'+end,out/(stem+'_strategy_'+end+'.v'))
  constants=re.findall(r'^Lemma\s+(\w+)\s*:',(out/(stem+'_strategy_proof.v')).read_text(),re.M)
  audit(stem+'-assumptions',[namespace+'.'+stem+'_strategy_proof'],[namespace+'.'+stem+'_strategy_proof.'+n for n in constants])
 nd=rd/'lower-neon';nd.mkdir();cpp('neon-parser',PKG/'contracts/neon_unit.c',nd/'unit.i',['-I'+str(LIB/'neon')])
 run('lower-neon',['python3',TOOL/'rvv_ptr_lower.py',nd/'unit.i','--isa','neon','--preprocessed','--config',TOOL/'config-neon-xc.json','--entry','test_neon','--out-dir',nd])
 rr=rd/'lower-rvv';run('lower-rvv',['python3',TOOL/'rvv_ptr_lower.py',PKG/'impl/f32-vsqrt.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rr])
 run('original-and-lowered-difftest',['python3',PKG/'difftest/run_originals.py','--repo',SH,'--run-dir',rd/'difftest','--lowered-rvv',rr,'--lowered-neon',nd,'--jobs',a.jobs],seconds=900)
 ds=json.loads((rd/'difftest/status.json').read_text());assert ds['regression_passed']
 assert len(ds['summary'])==16
 for cmd in ds['commands']:
  if cmd['label'].startswith('build-'):assert all(f in cmd['argv'] for f in ledger['compiler_flags'])
 assert all(v['non_nan_differences']==0 for v in ds['summary'].values())
 assert all(ds['summary'][f'rvv{v}-{ver}.out']['bit_differences']>0 for v in [128,256,512] for ver in ['72','11'])
 status['gates']['original_counterexample_and_lowering']=True
 # Fail closed on calls without a checked body or an authoritative library provider.
 def calls(text,entry):
  text=text[text.index('void '+entry+'('):];text=re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S)
  return set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',text))-{'if','while','for','sizeof',entry}
 ncalls=calls((nd/'unit.normalized.c').read_text(),'test_neon')
 rcalls=calls((rr/'f32-vsqrt.Bopt-rvv.lowered.c').read_text(),'test_rvv')
 assert ncalls=={'qcp_assert','qcpo_vld1q_f32','qcpo_vsqrtq_f32','qcpo_vst1q_f32','qcpo_vget_low_f32','qcpo_vget_high_f32','qcpo_vst1_f32','qcpo_vst1_lane_f32'}
 assert rcalls=={'assert','__riscv_vsetvl_e32m8','qcp_p_vle32_v_f32m8','qcp_p_vfsqrt_v_f32m8','qcp_p_vse32_v_f32m8','qcp_p_copy_vfloat32m8_t'}
 status['gates']['call_closure']={'neon':sorted(ncalls),'rvv':sorted(rcalls)}
 auth=rd/'library-headers';auth.mkdir();cpp('neon-authority',LIB/'neon/neon_contracts.h',auth/'neon.h')
 nr=rd/'neon';run('generate-neon',['python3',PKG/'proof/gen_neon.py','--lib',LIB,'--lowered',nd/'unit.normalized.c','--out',nr])
 nu=unit('neon',nr/'kernel.c','C24Neon',strategies+[(LIB/'neon/strategies','NeonStrategies')])
 nt=(nu/'flat.c').read_text()
 rows=check_library((auth/'neon.h').read_text(),nt,ncalls-{'qcp_assert'})
 prove('neon','C24Neon',['-Q',str(nu/'qcp'),'C24Neon'],'neon')
 for v in [128,256,512]:
  label='rvv'+str(v);out=rd/label
  run('generate-'+label,['python3',PKG/'proof/gen_rvv.py','--lib',LIB,'--lowered',rr/'f32-vsqrt.Bopt-rvv.lowered.c','--vlen',v,'--out',out])
  ex=['-Q',str(out/'qcp'),'C24Rvv'+str(v),'-Q',str(out/'layout'),'C24Layout'+str(v)]
  coq(label+'-layout',out/'layout/Layout.v',ex)
  ru=unit(label,out/'kernel.c','C24Rvv'+str(v),strategies)
  cpp('authority-'+str(v),LIB/f'rvv/rvv_contracts_vlen{v}.h',auth/f'rvv{v}.h')
  rows+=check_library((auth/f'rvv{v}.h').read_text(),(ru/'flat.c').read_text(),rcalls-{'assert'})
  prove(label,'C24Rvv'+str(v),ex,'rvv',v)
  sl='spec'+str(v);su=rd/sl
  run('generate-'+sl,['python3',PKG/'proof/gen_spec.py','--vlen',v,'--neon',nr/'kernel.c','--rvv',out/'kernel.c','--out',su])
  unit(sl,su/'kernel.c','C24Spec'+str(v),strategies)
  rows+=check_caller(nt,(ru/'flat.c').read_text(),(su/'flat.c').read_text())
  prove(sl,'C24Spec'+str(v),['-Q',str(su/'qcp'),'C24Spec'+str(v)],'spec',v)
 (rd/'contract-equality.json').write_text(json.dumps(rows,indent=2)+'\n');status['gates']['byte_exact_contracts_and_mutations']=True
 if a.frontends_only:
  assert a.development;save();print('Frontends stage complete; proofs and library gate pending.',flush=True);sys.exit(3)
 run('intrinsic-difftest',['python3',PKG/'difftest/intrinsics.py',rd/'intrinsic-difftest',rd],seconds=7100)
 ids=json.loads((rd/'intrinsic-difftest/status.json').read_text());assert ids['passed'] and ids['checked_model_files']==19 and ids['negative_controls_rejected']==2
 # NOT run on a13: the library's own 255-command gate (deps/intrinsics-v1.7.4/check.py) asserts the library's v174/tool-pins.json, which
 # pins the pre-migration hashes of env-exec.sh, coq-flags.json, gcc and python3 (all legitimately different on a13); the library files are
 # read-only and hash-pinned here, so the pins cannot be edited. The library's files are still pinned byte-for-byte via ledger package_sha256,
 # and the intrinsic difftest above re-executes the 19 model checks used by this kernel on QEMU 7.2 and 11.1.3.
 status['gates']['library_v174_full_gate']='skipped on a13: library tool-pins.json predates the migrated env-exec.sh/coq-flags.json/gcc/python3 hashes (see REPORT)'
 status['gates']['intrinsic_model_difftest']=True
 status.update(passed=not a.development,partial=a.development,whole_kernel_verified=not a.development,rc=3 if a.development else 0,conclusion='Originals differ in NaN bits only; C-018 (disjoint buffers) conditional, with no NaN/finiteness/sign condition on the input, C-level partial correctness and R-000 (value equality or both NaN) of the two outputs verified for VLEN128/256/512.')
except Exception as e:status.update(error=str(e));print('FAILED:',str(e),flush=True)
finally:save()
print(json.dumps({k:status[k] for k in ['rc','passed','partial','whole_kernel_verified','seconds']}),flush=True)
sys.exit(status['rc'])

