#!/usr/bin/env python3
"""Fresh, relocatable whole-kernel gate. Partial runs always return nonzero."""
import argparse,hashlib,json,os,re,resource,shutil,subprocess,sys,time
from pathlib import Path
from environment import PKG,ROOT,LIB,ENV
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True);a=p.parse_args();assert a.jobs in [8,32]
rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir()),'Run directory must be empty.';rd.mkdir(parents=True,exist_ok=True)
start=time.monotonic();status=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,rc=3,passed=False,partial=True,whole_kernel_verified=False,commands=[],gates={})
env=dict(os.environ,VEKTO_REPO=str(ROOT),VEKTO_JOBS=str(a.jobs),RVV_PTR_LOWER_REPO=str(ROOT))
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];deps=rd/'coq';base=[]
for ns in ['VektoRvv','NeonLib','C26','C26Strategies','C26NeonStrategies']:
 (deps/ns).mkdir(parents=True);base+=['-Q',str(deps/ns),ns]
allowed={s.split('#')[0].strip() for s in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if s.split('#')[0].strip()}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save():
 status['seconds']=time.monotonic()-start;status['children_rusage_cumulative']=list(resource.getrusage(resource.RUSAGE_CHILDREN));(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
def run(label,argv,seconds=900,memory=32*1024**3):
 command=['timeout',str(seconds),'prlimit','--as='+str(memory),'--',*map(str,argv)]
 t=time.monotonic();r=subprocess.run(command,cwd=PKG,env=env,capture_output=True,text=True)
 (rd/(label+'.log')).write_text(r.stdout+r.stderr);status['commands'].append(dict(label=label,argv=command,cwd=str(PKG),rc=r.returncode,seconds=time.monotonic()-t,timeout=seconds,memory_bytes=memory));save()
 assert r.returncode==0,(label,r.returncode,'see '+str(rd/(label+'.log')))
 return r.stdout+r.stderr
def coq(label,file,extra=()):
 out=run(label,[ENV,*flags,*base,*extra,file]);names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',out,re.M))-{'Axioms'};assert not names-allowed,(label,names-allowed)
def compile_source(sub,name,ns):
 dest=deps/ns/(name+'.v');shutil.copyfile(LIB/sub/(name+'.v'),dest);coq(name,dest)
def qcp(label,unit,ns,side):
 run(label+'-cpp',['gcc','-E','-P','-CC','-nostdinc',unit/'kernel.c','-o',unit/'flat.c'])
 argv=[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(unit/'flat.c'),'--coq-output-dir='+str(unit/'qcp'),'--coq-logic-path='+ns,'-slp',PKG/'proof/strategies','C26Strategies']
 if side=='neon':argv+=['-slp',LIB/'neon/strategies','C26NeonStrategies']
 run(label,argv,memory=64*1024**3)
 out=run(label+'-B1',[sys.executable,PKG/'proof/scan_goal.py',unit/'qcp/flat_goal.v']);assert '0 VCs with duplicate-address LHS' in out
 extra=['-Q',unit/'qcp',ns]
 if side!='spec':extra+=['-Q',unit/'layout','C26NeonLayout' if side=='neon' else 'C26Layout'+ns.removeprefix('C26Rvv')]
 coq(label+'-goal',unit/'qcp/flat_goal.v',extra)
def verify(label,unit,side,v=128):
 run(label,[sys.executable,PKG/'proof/verify_vcs.py','--deps',deps,'--unit',unit,'--side',side,'--vlen',v,'--jobs',a.jobs],seconds=3600)
 s=json.loads((unit/'proofs/status.json').read_text());assert s['rc']==0 and not s['partial'] and s['body_verified'];status['gates'][label]=s['total'];save()
def contracts():
 def tokens(s):return re.findall(r'\S+',re.sub(r'\s+',' ',s).strip())
 # Only whitespace may differ; retain signature, names, qualifiers and all annotations.
 def extract(s,n):
  s=s[s.index('void '+n+'('):];return ''.join(s[:s.index('*/')+2].split())
 checks=[]
 for v in [128,256,512]:
  s=(rd/f'spec{v}/kernel.c').read_text()
  for n,u in [('test_neon',rd/'neon'),('test_rvv',rd/f'rvv{v}')]:
   expected=extract((u/'kernel.c').read_text(),n);actual=extract(s,n);assert expected==actual
   for i in range(len(actual)):assert expected!=actual[:i]+'#MUTATION#'+actual[i+1:]
   checks.append(dict(vlen=v,function=n,exact=True,mutations_rejected=len(actual)))
 (rd/'contract-equality.json').write_text(json.dumps(checks,indent=2)+'\n')
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 shutil.copyfile(PKG/'ledger.json',rd/'ledger.snapshot.json')
 status['ledger_sha256']=sha(PKG/'ledger.json')
 status['frozen_sources_sha256']=ledger['frozen_sources_sha256']
 for group in ['package_sha256','frozen_sources_sha256','vendor_sha256']:
  for path,h in ledger[group].items():assert sha(PKG/path)==h,(group,path)
 for path,h in ledger['intrinsics']['sha256'].items():assert sha(LIB/path)==h,path
 for line in (LIB/'SHA256SUMS').read_text().splitlines():
  h,name=line.split(maxsplit=1);assert sha(LIB/name)==h,name
 for path,h in ledger['external_tools_sha256'].items():assert sha(ROOT/path)==h,path
 status['gates']['pins']=True;save();print('pins',flush=True)
 # Copy only source library modules; every .vo is generated in the fresh run directory.
 for sub,name,ns in [('rvv','RvvModel','VektoRvv'),('rvv','RvvNan','VektoRvv'),('neon','NeonLib','NeonLib'),('neon','NeonLibFacts','NeonLib')]:compile_source(sub,name,ns)
 for name in ['RvvLane','FloatOrder','FloatBridge','CompareBridge','LaneBridge','KernelModel','Memory','NeonLists','Observation','SpecMemory','Witness']:
  dest=deps/'C26'/(name+'.v');shutil.copyfile(PKG/'proof/coq'/(name+'.v'),dest);coq(name,dest)
 status['gates']['model_and_witness']=True;save();print('models',flush=True)
 # Use only the frozen, package-local rule tool.
 vendor=PKG/'tools-vendor';lr=rd/'lower-rvv';ln=rd/'lower-neon'
 run('lower-rvv',[sys.executable,'-I',vendor/'rvv_ptr_lower.py',PKG/'impl/f32-vmin.Bopt-rvv.c','--out-dir',lr,'--isa','rvv'])
 run('neon-preprocess',['gcc','-E','-P','-CC','-nostdinc','-I',LIB/'neon','-include',PKG/'contracts/neon_prelude.h',PKG/'impl/f32-vmin.A-neon.c','-o',rd/'neon-unit.c'])
 run('lower-neon',[sys.executable,'-I',vendor/'rvv_ptr_lower.py',rd/'neon-unit.c','--out-dir',ln,'--isa','neon','--preprocessed','--config',vendor/'config-neon-xc.json'])
 # Native original and generated helper bodies, including the C comparator, execute here.
 run('originals',[sys.executable,PKG/'difftest/run_originals.py','--repo',ROOT,'--out',rd/'originals','--jobs',a.jobs,'--neon-dir',ln,'--rvv-dir',lr],seconds=1800)
 s=json.loads((rd/'originals/status.json').read_text());assert s['rc']==0 and not s['partial'] and s['counterexample_reproduced'] and s['generated_copy_body_executed'] and s['comparator_original_body_executed'];status['gates']['originals_and_generated_helpers']=True
 run('intrinsics',[sys.executable,PKG/'difftest/intrinsics.py',rd/'intrinsics',deps],seconds=3600)
 s=json.loads((rd/'intrinsics/status.json').read_text());assert s['rc']==0 and s['checked_model_files']==19 and s['negative_controls_rejected']==2;status['gates']['intrinsics']=True
 builds=[]
 for file in [rd/'originals/status.json',rd/'intrinsics/status.json']:
  for command in json.loads(file.read_text())['commands']:
   argv=command['argv']
   if 'cc' in argv:
    assert command['rc']==0
    assert set(ledger['environment']['compiler_flags'])=={'-ffp-contract=off','-fno-fast-math'}
    assert all(flag in argv for flag in ledger['environment']['compiler_flags']) and '-ffast-math' not in argv
    builds.append(argv)
 assert len(builds)==7,len(builds)
 (rd/'compiler-flags.json').write_text(json.dumps(builds,indent=2)+'\n');status['gates']['compiler_flags']=True
 save();print('difftests',flush=True)
 for name,src,ns in [('c26_array',PKG/'proof/strategies/c26_array.strategies','C26Strategies'),('c26_compare_array',PKG/'proof/strategies/c26_compare_array.strategies','C26Strategies'),('neon_array',LIB/'neon/strategies/neon_array.strategies','C26NeonStrategies')]:
  run(name+'-generate',[ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(src),'--coq-output-dir='+str(deps/ns),'--coq-logic-path='+ns],memory=64*1024**3)
  proof=(LIB/'neon/strategies/neon_array_strategy_proof.v').read_text().replace('From neon_array','From C26NeonStrategies') if name=='neon_array' else (PKG/f'proof/coq/{name}_strategy_proof.v').read_text()
  (deps/ns/(name+'_strategy_proof.v')).write_text(proof)
  for suffix in ['_strategy_goal','_strategy_proof']:coq(name+suffix,deps/ns/(name+suffix+'.v'))
 # Full bodies at each hardware profile.
 nu=rd/'neon';run('gen-neon',[sys.executable,PKG/'proof/gen_neon_unit.py',LIB,'neon',ln/'neon-unit.normalized.c',nu]);coq('layout-neon',nu/'layout/Layout.v',['-Q',nu/'layout','C26NeonLayout']);qcp('qcp-neon',nu,'C26Neon','neon');verify('verify-neon',nu,'neon')
 for v in [128,256,512]:
  ru=rd/f'rvv{v}';run('gen-rvv'+str(v),[sys.executable,PKG/'proof/gen_rvv_unit.py','--lib',LIB,'--lowered',lr/'f32-vmin.Bopt-rvv.lowered.c','--out',ru,'--vlen',v]);coq('layout-rvv'+str(v),ru/'layout/Layout.v',['-Q',ru/'layout','C26Layout'+str(v)]);qcp('qcp-rvv'+str(v),ru,'C26Rvv'+str(v),'rvv');verify('verify-rvv'+str(v),ru,'rvv',v)
  su=rd/f'spec{v}';run('gen-spec'+str(v),[sys.executable,PKG/'proof/gen_spec_unit.py',v,nu/'kernel.c',ru/'kernel.c',su]);qcp('qcp-spec'+str(v),su,'C26Spec'+str(v),'spec');verify('verify-spec'+str(v),su,'spec',v)
 contracts();status['gates']['contract_equality_and_mutation']=True
 # The source bodies call only these reviewed intrinsic/library operations.
 closures={}
 for label,u,entry in [('neon',nu,'test_neon'),('rvv',rd/'rvv128','test_rvv')]:
  src=(u/'kernel.c').read_text();body=src[src.index('void '+entry+'('):];body=body[body.index('{'):];body=re.sub(r'/\*.*?\*/|//[^\n]*','',body,flags=re.S)
  calls=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body))-{'if','while','for','sizeof','assert'}
  calls.discard('XNN_UNLIKELY');allowed_calls=set(re.findall(r'\b(?:void|size_t)\s+([A-Za-z_]\w*)\(', (LIB/('neon/neon_contracts.h' if label=='neon' else 'rvv/rvv_contracts_vlen128.h')).read_text()))|{'qcp_assert'}
  assert calls<=allowed_calls,(label,calls-allowed_calls);closures[label]=sorted(calls)
 for label,file,expected in [('equivalent',PKG/'spec.c',{'test_neon','test_rvv','compare_outputs'}),('compare_outputs',PKG/'spec/compare.c',set())]:
  body=file.read_text();body=body[body.index('{'):];body=re.sub(r'/\*.*?\*/|//[^\n]*','',body,flags=re.S)
  calls=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body))-{'if','while','for','sizeof'}
  assert calls==expected,(label,calls);closures[label]=sorted(calls)
 (rd/'call-closure.json').write_text(json.dumps(closures,indent=2)+'\n');status['gates']['call_closure']=True
 assert a.jobs==32,'A development run is not the final 32-worker gate.'
 status.update(rc=0,passed=True,partial=False,whole_kernel_verified=True,result='Originals inequivalent; unchanged bodies conditionally equivalent under C-017/C-018 for VLEN 128/256/512.')
except Exception as e:status['error']=repr(e)
finally:save()
print(json.dumps({k:status[k] for k in ['rc','partial','whole_kernel_verified','seconds']}),flush=True)
if status.get('error'):print(status['error'],flush=True)
sys.exit(status['rc'])
