#!/usr/bin/env python3
"""Fresh E1 f32-vdiv replay. No cached proof or admitted stub is accepted."""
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
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--repo-root',type=Path);p.add_argument('--arm-root',type=Path,default=Path('/scratch/meridian/88/tools/armtools'));p.add_argument('--qemu72-root',type=Path,default=Path('/scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/qemu-7.2'));p.add_argument('--development',action='store_true');p.add_argument('--models-only',action='store_true');p.add_argument('--generate-only',action='store_true');a=p.parse_args()
assert a.jobs==(8 if a.development else 32)
ROOT=a.repo_root.resolve() if a.repo_root else root_path();ARM=a.arm_root.resolve();Q72=a.qemu72_root.resolve();rd=a.run_dir.resolve()
assert not rd.exists() or not any(rd.iterdir()),'run directory must be empty'
rd.mkdir(parents=True,exist_ok=True)
LIB=PKG/'deps/intrinsics-v1.7.4';TOOL=PKG/'tools-vendor/rvv_ptr_lower';ENV=ROOT/'.local/qcp/env-exec.sh'
# nanfree/a13 relocation: zig and QEMU live in ARM (armtools); rvv_ptr_lower finds them under a repo-relative path, so give it a symlink root.
SH=rd/'toolroot';(SH/'research/sol-pipeline-comparison-20261030/tools').mkdir(parents=True)
for _n in ['ziglang','qemu-11.1.3-dl']:(SH/'research/sol-pipeline-comparison-20261030/tools'/_n).symlink_to(ARM/_n)
(SH/'benchmark').mkdir();(SH/'benchmark/XNNPACK').symlink_to(PKG/'deps/xnnpack-867d5a34')  # XNNPACK 867d5a34 header subset (src/xnnpack, include), `git archive` of the pinned commit; files pinned in ledger package_sha256
env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1",RVV_PTR_LOWER_REPO=str(SH),VEKTO_REPO_ROOT=str(ROOT),VEKTO_ARM_TOOLS=str(ARM),VEKTO_QEMU72=str(Q72),VEKTO_JOBS=str(a.jobs),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
allowed={l.split('#')[0].strip() for l in (PKG/'deps/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if l.split('#')[0].strip()}
start=time.monotonic();status=dict(started_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),argv=[sys.executable,*sys.argv],jobs=a.jobs,passed=False,partial=True,whole_kernel_verified=False,rc=3,commands=[],gates={})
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
for n in ['VektoRvv','NeonLib','C23','C23Strategies','NeonStrategies']:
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
strategies=[(PKG/'proof/strategies','C23Strategies')]
def prove(label,ns,extra,kind,vlen=128):
 out=rd/label;goal=(out/'qcp/flat_goal.v').read_text();stub=(out/'qcp/flat_proof_auto.v').read_text();pre=stub[:stub.index('Lemma ')]
 names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M);assert names and len(names)==len(set(names))
 assert len(names)=={'neon':60,'rvv':71,'spec':21}[kind],(label,'VC coverage')
 vcns='C23VC_'+label;vdir=out/'vcs';vdir.mkdir();ex=[*extra,'-Q',str(vdir),vcns]
 coq(label+'-goal',out/'qcp/flat_goal.v',extra)
 def one(item):
  i,name=item;body=(PKG/'proof/manual'/(name+'.v.inc')).read_text().replace('@M@',str(vlen//8));assert 'Admitted'not in body and not re.search(r'\btimeout\s+\d',body)
  path=vdir/f'VC{i:03}.v';imports='From C23 Require Import Model Arithmetic Blocks MemoryExtra Observation SpecMemory.\n'
  if kind=='rvv':imports+=f'From C23Layout{vlen} Require Import Layout.\n'
  path.write_text(pre+imports+f'Lemma proof_of_{name} : {name}.\n'+body)
  coq(label+'-'+path.stem,path,ex);return path.stem,name
 results=pool(one,list(enumerate(names)))
 final=vdir/'Final.v';sources=' '.join(m for m,n in results)
 text=f'From {ns} Require Import flat_goal.\nFrom {vcns} Require Import {sources}.\nModule Checked : VC_Correct.\nInclude C23Strategies.c23_array_strategy_proof.\n'
 if kind=='neon':text+='Include NeonStrategies.neon_array_strategy_proof.\n'
 if kind=='spec':text+='Include C23Strategies.c23_compare_array_strategy_proof.\n'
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
 for rel,digest in ledger['qemu72_sha256'].items():assert sha(Q72/rel)==digest,rel  # QEMU 7.2 static binaries (archived copy; hashes equal the original ledger's)
 for name,digest in ledger['system_tools_sha256'].items():assert sha(shutil.which(name))==digest,name
 assert sha(LIB/'MANIFEST-v174.json')==ledger['library_manifest_sha256']
 assert sha(LIB/'SHA256SUMS-v174')==ledger['library_sums_sha256']
 pair=json.loads((PKG/'impl/pairing.json').read_text())
 assert ledger['A']['blob']==pair['up_source'] and ledger['Bopt']['blob']==pair['final_blob']
 for side,suffix in [('A','A-neon'),('Bopt','Bopt-rvv')]:
  data=(PKG/('impl/f32-vdiv.'+suffix+'.c')).read_bytes()
  blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
  assert blob==ledger[side]['blob']
 status['gates']['identity']=True
 # No-NaN-condition gate: after stripping comments, spec.c, spec/compare.c and the generator templates must not mention NaN/finite/sign predicates in Require.
 def nocomment(t):return re.sub(r'/\*(?!@).*?\*/|//[^\n]*','',t,flags=re.S)
 for f in [PKG/'spec.c',PKG/'proof/gen_neon.py',PKG/'proof/gen_rvv.py']:
  for blk in re.findall(r'Require(.*?)Ensure',nocomment(f.read_text()),re.S):
   assert not re.search(r'isnan|nan|finite|C-017|div_ok|\b\w*_ok\b(?<!vsl_ok)|fp32_div',blk.replace('vsl_ok','VSL')),(str(f),'NaN/finite condition in Require')
 status['gates']['no_nan_condition_in_require']=True
 for n in ['RvvModel','RvvNan']:shutil.copyfile(LIB/f'rvv/{n}.v',rd/f'coq/VektoRvv/{n}.v')
 for n in ['NeonLib','NeonLibFacts']:shutil.copyfile(LIB/f'neon/{n}.v',rd/f'coq/NeonLib/{n}.v')
 for src in(PKG/'proof/coq').glob('*.v'):shutil.copyfile(src,rd/'coq/C23'/src.name)
 pool(lambda x:coq('lib-'+x[0],rd/x[1]),[('RvvModel','coq/VektoRvv/RvvModel.v'),('NeonLib','coq/NeonLib/NeonLib.v')])
 pool(lambda x:coq('lib-'+x[0],rd/x[1]),[('RvvNan','coq/VektoRvv/RvvNan.v'),('NeonLibFacts','coq/NeonLib/NeonLibFacts.v')])
 for layer in [['Model','Counterexample'],['Arithmetic'],['Blocks','Observation','SpecMemory'],['MemoryExtra','Witness']]:pool(lambda n:coq('model-'+n,rd/f'coq/C23/{n}.v'),layer)
 audit('numerical-assumptions',['C23.Model','C23.Observation','C23.Arithmetic','C23.Blocks','C23.Witness','C23.Counterexample'],['C23.Arithmetic.neon_div_qcp','C23.Arithmetic.neon_div_lane','C23.Blocks.neon_store_piece','C23.Blocks.rvv_div_block','C23.Observation.div_related_outputs','C23.Model.div_related_app','C23.Witness.spec_witness','C23.Counterexample.original_nan_lane_difference'])
 status['gates']['numeric_and_witness']=True
 if a.models_only:
  save();print('Model stage complete; full gate remains pending.',flush=True);sys.exit(3)
 for stem,where,namespace in [('c23_array',PKG/'proof/strategies','C23Strategies'),('c23_compare_array',PKG/'proof/strategies','C23Strategies'),('neon_array',LIB/'neon/strategies','NeonStrategies')]:
  out=rd/'coq'/namespace
  run('generate-'+stem,[ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(where/(stem+'.strategies')),'--coq-output-dir='+str(out),'--coq-logic-path='+namespace],memory=68719476736)
  src=where/(stem+'_strategy_proof.v') if stem=='neon_array' else PKG/'proof/coq/Strategies'/(stem+'_strategy_proof.v')
  text=src.read_text().replace('From neon_array Require Import','From NeonStrategies Require Import')
  (out/(stem+'_strategy_proof.v')).write_text(text)
  for end in ['goal','proof']:coq(stem+'-'+end,out/(stem+'_strategy_'+end+'.v'))
 strategy_modules=['C23Strategies.c23_array_strategy_proof','C23Strategies.c23_compare_array_strategy_proof','NeonStrategies.neon_array_strategy_proof']
 strategy_constants=[]
 for module in strategy_modules:
  folder=rd/'coq'/module.split('.')[0]
  text=(folder/(module.split('.')[1]+'.v')).read_text()
  strategy_constants.extend(module+'.'+n for n in re.findall(r'^Lemma (\w+)\s*:',text,re.M))
 audit('strategy-assumptions',strategy_modules,strategy_constants)
 print('models and strategies compiled',flush=True);save()
 nd=rd/'lower-neon';nd.mkdir();cpp('neon-parser',PKG/'contracts/neon_unit.c',nd/'unit.i',['-I'+str(LIB/'neon')])
 run('lower-neon',['python3',TOOL/'rvv_ptr_lower.py',nd/'unit.i','--isa','neon','--preprocessed','--config',TOOL/'config-neon-xc.json','--entry','test_neon','--out-dir',nd])
 rr=rd/'lower-rvv';run('lower-rvv',['python3',TOOL/'rvv_ptr_lower.py',PKG/'impl/f32-vdiv.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rr])
 run('original-and-lowered-difftest',['python3',PKG/'difftest/run.py','--root',ROOT,'--out',rd/'difftest','--lowered',rr,'--lowered-neon',nd,'--jobs',a.jobs],seconds=900)
 ds=json.loads((rd/'difftest/status.json').read_text());assert ds['regression_passed'] and not ds['originals_bit_equivalent']
 for cmd in ds['commands']:
  if cmd['label'].startswith('build-'):assert all(f in cmd['argv'] for f in ledger['compiler_flags'])
 assert all(v['non_nan_output_differences']==0 for v in ds['stats'].values())
 status['gates']['original_counterexample_and_lowering']=True
 # Authoritative preprocessed header snapshots for byte-exact contract checks.
 auth=rd/'library-headers';auth.mkdir();cpp('neon-authority',LIB/'neon/neon_contracts.h',auth/'neon.h')
 nr=rd/'neon';run('generate-neon',['python3',PKG/'proof/gen_neon.py','--lib',LIB,'--lowered',nd/'unit.normalized.c','--out',nr])
 nu=unit('neon',nr/'kernel.c','C23Neon',strategies+[(LIB/'neon/strategies','NeonStrategies')])
 nt=(nu/'flat.c').read_text();an=set(re.findall(r'\b(qcpo_\w+|qcp_copy_\w+)\s*\(', (nd/'unit.normalized.c').read_text()[ (nd/'unit.normalized.c').read_text().index('void test_neon('):]))
 contract_rows=check_library((auth/'neon.h').read_text(),nt,an)
 if not a.generate_only:prove('neon','C23Neon',['-Q',str(nu/'qcp'),'C23Neon'],'neon')
 for v in [128,256,512]:
  label='rvv'+str(v);out=rd/label
  run('generate-'+label,['python3',PKG/'proof/gen_rvv.py','--lib',LIB,'--lowered',rr/'f32-vdiv.Bopt-rvv.lowered.c','--vlen',v,'--out',out])
  ex=['-Q',str(out/'qcp'),'C23Rvv'+str(v),'-Q',str(out/'layout'),'C23Layout'+str(v)]
  coq(label+'-layout',out/'layout/Layout.v',ex)
  ru=unit(label,out/'kernel.c','C23Rvv'+str(v),strategies)
  cpp('authority-'+str(v),LIB/f'rvv/rvv_contracts_vlen{v}.h',auth/f'rvv{v}.h')
  lowered=(rr/'f32-vdiv.Bopt-rvv.lowered.c').read_text();bn=set(re.findall(r'\b(qcp_p_\w+|__riscv_vsetvl\w*)\s*\(',lowered[lowered.index('void test_rvv('):]))
  contract_rows+=check_library((auth/f'rvv{v}.h').read_text(),(ru/'flat.c').read_text(),bn)
  if not a.generate_only:prove(label,'C23Rvv'+str(v),ex,'rvv',v)
  sl='spec'+str(v);su=rd/sl
  run('generate-'+sl,['python3',PKG/'proof/gen_spec.py',v,nr/'kernel.c',out/'kernel.c',su])
  unit(sl,su/'kernel.c','C23Spec'+str(v),strategies)
  contract_rows+=check_caller(nt,(ru/'flat.c').read_text(),(su/'flat.c').read_text())
  if not a.generate_only:prove(sl,'C23Spec'+str(v),['-Q',str(su/'qcp'),'C23Spec'+str(v)],'spec',v)
 (rd/'contract-equality.json').write_text(json.dumps(contract_rows,indent=2)+'\n');status['gates']['byte_exact_contracts_and_mutations']=True
 if a.generate_only:
  save();print('Generated all goals; proofs pending.',flush=True);sys.exit(3)
 run('intrinsic-difftest',['python3',PKG/'difftest/intrinsics.py',rd/'intrinsic-difftest',rd],seconds=7100)
 ids=json.loads((rd/'intrinsic-difftest/status.json').read_text());assert ids['passed'] and ids['checked_model_files']==22 and ids['negative_controls_rejected']==2
 for cmd in ids['commands']:
  if cmd['label'].startswith('build-'):assert all(f in cmd['argv'] for f in ['-ffp-contract=off','-fno-fast-math'])
 status['gates']['intrinsic_model_difftest']=True
 status.update(passed=not a.development,partial=a.development,whole_kernel_verified=not a.development,rc=3 if a.development else 0,conclusion='Originals differ in NaN payload bits only; with no NaN/finiteness condition (C-017b removed) and only C-018 (buffers pairwise disjoint) plus length/pointer/readable-tail conditions, whole-kernel partial correctness and NEON == RVV (outputs equal, or both NaN) verified for VLEN128/256/512.')
except Exception as e:status.update(error=str(e));print('FAILED:',str(e),flush=True)
finally:save()
print(json.dumps({k:status[k] for k in ['rc','passed','partial','whole_kernel_verified','seconds']}),flush=True)
sys.exit(status['rc'])
