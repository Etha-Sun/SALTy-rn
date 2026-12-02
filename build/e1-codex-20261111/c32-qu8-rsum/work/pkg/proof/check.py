"""Fresh package replay. A partial run can never report whole-kernel success."""
import argparse,concurrent.futures,hashlib,json,os,re,resource,shutil,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
os.environ['PYTHONDONTWRITEBYTECODE']='1'
from paths import PKG,REPO,LIB,TOOLS
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);p.add_argument('--stage',choices=['prepare','qcp','models','vc']);a=p.parse_args()
assert a.jobs in [8,32]
if a.stage is None:assert a.jobs==32
r=Path(a.run_dir).resolve();assert not r.exists() or not any(r.iterdir());r.mkdir(parents=True,exist_ok=True)
t0=time.monotonic();records=[]
s=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,rc=3,partial=True,whole_kernel_verified=False,commands=records,gates={},pending=[])
def save():
 s['seconds']=time.monotonic()-t0;(r/'status.json').write_text(json.dumps(s,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(label,args,seconds=300,memory=64):
 cmd=['timeout',str(seconds),'prlimit','--as='+str(memory*1024**3),'--',*map(str,args)];t=time.monotonic()
 with (r/(label+'.log')).open('w') as f:q=subprocess.run(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
 records.append(dict(label=label,argv=cmd,cwd=str(r),rc=q.returncode,seconds=time.monotonic()-t,timeout_seconds=seconds,memory_bytes=memory*1024**3,resource_children=list(resource.getrusage(resource.RUSAGE_CHILDREN))))
 save()
 if q.returncode:raise RuntimeError(label+': rc='+str(q.returncode))
def coq(label,path,extra=()):
 run(label,[REPO/'.local/qcp/env-exec.sh',*flags,*base,*extra,path],seconds=300,memory=32)
def prepare():
 ledger=json.loads((PKG/'ledger.json').read_text())
 expected=set(ledger['sources'])|set(ledger['tools_vendor'])|set(ledger['package_files'])|{'ledger.json'}
 actual={str(p.relative_to(PKG)) for p in PKG.rglob('*') if p.is_file()}
 assert actual==expected,sorted(actual^expected)
 for p in [*(PKG/'proof/coq').glob('*.v'),*(PKG/'proof/manual').rglob('*.v.inc')]:
  assert not re.search(r'\b(?:Axiom|Parameter|Admitted|admit)\b',p.read_text()),str(p)
  assert not re.search(r'\btimeout\s+\d',p.read_text()),str(p)
 for k in ['sources','tools_vendor','package_files']:
  for name,h in ledger[k].items():assert sha(PKG/name)==h,name
 for name,h in ledger['library']['manifests'].items():assert sha(LIB/name)==h,name
 for name,h in ledger['external_files'].items():assert sha(REPO/name)==h,name
 for name,h in ledger['system_tools'].items():assert sha(Path(shutil.which(name)))==h,name
 assert sha(Path(sys.executable))==ledger['system_tools']['python3']
 for name,h in ledger['isa_tools'].items():assert sha(TOOLS/name)==h,name
 assert ledger['compiler_flags']==['-O2','-static','-ffp-contract=off']
 for line in (LIB/'SHA256SUMS-v174').read_text().splitlines():
  h,name=line.split(maxsplit=1);assert sha(LIB/name.lstrip('*'))==h,name
 s['gates']['source-tool-library-identity']=True;save()
 run('prepare',[sys.executable,PKG/'proof/prepare.py','--run-dir',r/'lower'])
 run('original-and-lowered-difftest',[sys.executable,PKG/'difftest/run.py','--jobs',a.jobs,'--run-dir',r/'difftest','--lower-neon',r/'lower/neon','--lower-rvv',r/'lower/rvv'],seconds=600,memory=32)
 s['gates']['original-and-lowered-difftest']=True;save()
def qcp():
 for label,v in [('neon',None),('rvv128',128),('rvv256',256),('rvv512',512)]:
  d=r/label
  args=[sys.executable,PKG/'proof'/('gen_neon.py' if v is None else 'gen_rvv.py'),r/'lower'/('neon/neon.normalized.c' if v is None else 'rvv/qu8-rsum.Bopt-rvv.lowered.c'),d]
  if v:args.append(v)
  run('annotate-'+label,args)
  shutil.copyfile(PKG/'proof/strategies/c32.strategies',d/'c32.strategies')
  run('cpp-'+label,['gcc','-E','-P','-CC',d/'kernel.c','-o',d/'unit.c'])
  run('qcp-'+label,[REPO/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'unit.c'),'--coq-output-dir='+str(d/'proof'),'--coq-logic-path=C32'+label.capitalize()],seconds=600)
  assert 'Successfully finished symbolic execution' in (r/('qcp-'+label+'.log')).read_text()
  s['gates']['qcp-'+label]=True;save()
 for v in [128,256,512]:
  d=r/f'spec{v}';d.mkdir()
  shutil.copyfile(PKG/'proof/strategies/c32.strategies',d/'c32.strategies')
  run(f'cpp-spec{v}',['gcc','-E','-P','-CC','-DC32_N='+str(v//4),PKG/'spec.c','-o',d/'unit.c'])
  run(f'qcp-spec{v}',[REPO/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'unit.c'),'--coq-output-dir='+str(d/'proof'),'--coq-logic-path=C32Spec'+str(v)])
 s['gates']['spec-qcp']=True
 run('B1-scan',[sys.executable,REPO/'build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py',*[r/label/'proof/unit_goal.v' for label in ['neon','rvv128','rvv256','rvv512','spec128','spec256','spec512']]])
 log=(r/'B1-scan.log').read_text();assert re.search(r'TOTAL:.* 0 VCs with duplicate-address LHS in 7 files',log),log[-1500:]
 s['gates']['B1-scan']=True

def models():
 for name in ['NeonLib','VektoRvv','C32','Strategies']:(r/'coq'/name).mkdir(parents=True,exist_ok=True)
 for name in ['NeonLib','NeonLibFacts','NeonLibLengths','NeonV174Facts']:shutil.copyfile(LIB/f'neon/{name}.v',r/f'coq/NeonLib/{name}.v')
 shutil.copyfile(LIB/'rvv/RvvModel.v',r/'coq/VektoRvv/RvvModel.v')
 for p in (PKG/'proof/coq').glob('*.v'):
  if p.name!='c32_strategy_proof.v':shutil.copyfile(p,r/'coq/C32'/p.name)
 run('strategy-generate',[REPO/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(PKG/'proof/strategies/c32.strategies'),'--coq-output-dir='+str(r/'coq/Strategies'),'--coq-logic-path=C32Strategies'])
 shutil.copyfile(PKG/'proof/coq/c32_strategy_proof.v',r/'coq/Strategies/c32_strategy_proof.v')
 for label in ['NeonLib/NeonLib','VektoRvv/RvvModel','C32/Reduction','Strategies/c32_strategy_goal','Strategies/c32_strategy_proof','NeonLib/NeonLibFacts','NeonLib/NeonLibLengths','NeonLib/NeonV174Facts','C32/NeonSum','C32/RvvSum','C32/RvvAutomation','C32/Witness']:
  coq('coq-'+label.replace('/','-'),r/('coq/'+label+'.v'))
 audit=r/'coq/C32/StrategyAudit.v';audit.write_text('Require C32Strategies.c32_strategy_proof.\n'+''.join(f'Print Assumptions C32Strategies.c32_strategy_proof.c32_strategy{i}_correctness.\n' for i in [1,2,3,4]))
 coq('strategy-assumptions',audit)
 allowed={x.split('#')[0].strip() for x in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
 log=(r/'strategy-assumptions.log').read_text();names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'};assert names<=allowed,names-allowed
 s['gates']['models-and-strategy']=True
 witness_audit=r/'coq/C32/WitnessAudit.v';witness_audit.write_text('Require C32.Witness.\nPrint Assumptions C32.Witness.admissible_vf_exists.\n')
 coq('witness-nonempty-assumptions',witness_audit)
 wlog=(r/'witness-nonempty-assumptions.log').read_text();wnames=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',wlog,re.M))-{'Axioms'};assert wnames<=allowed,wnames-allowed
save()
try:
 flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 base=[]
 for name in ['NeonLib','VektoRvv','C32'] : base+=['-Q',str(r/'coq'/name),name]
 base+=['-Q',str(r/'coq/Strategies'),'C32Strategies']
 prepare()
 if a.stage!='prepare':qcp()
 if a.stage not in ['prepare','qcp']:models()
 if a.stage in [None,'vc']:
  for label in ['neon','rvv128','rvv256','rvv512','spec128','spec256','spec512']:
   run('prove-'+label,[sys.executable,PKG/'proof/prove.py','--jobs',a.jobs,'--unit-dir',r/label,'--label',label,'--coq-root',r/'coq','--run-dir',r/('certificate-'+label),'--timeout',600],seconds=6600,memory=64)
   cert=json.loads((r/('certificate-'+label)/'status.json').read_text())
   assert cert['rc']==0 and cert['unit_verified'] and not cert['partial'] and cert['proved']==cert['total'] and not cert['unknown_assumptions']
   s['gates']['VC_Correct-'+label]=True;save()
  run('source-contract-closure',[sys.executable,PKG/'proof/audit.py','--run-root',r],seconds=300,memory=32)
  s['gates']['contract-byte-mutation-copy-closure']=True
  if a.stage is None:
   ledger=json.loads((PKG/'ledger.json').read_text())
   expected=set(ledger['sources'])|set(ledger['tools_vendor'])|set(ledger['package_files'])|{'ledger.json'}
   assert {str(p.relative_to(PKG)) for p in PKG.rglob('*') if p.is_file()}==expected
   for k in ['sources','tools_vendor','package_files']:
    for name,h in ledger[k].items():assert sha(PKG/name)==h,name
   s['gates']['package-unchanged-after-replay']=True
   s.update(rc=0,partial=False,whole_kernel_verified=True)
 if a.stage:s['pending'].append('Development stage only; not a complete gate')
 save();print(json.dumps({k:v for k,v in s.items() if k in ['rc','partial','whole_kernel_verified','gates','pending']}))
except Exception as e:
 s.update(rc=1,error=str(e));save();print(str(e),file=sys.stderr)
sys.exit(s['rc'])
