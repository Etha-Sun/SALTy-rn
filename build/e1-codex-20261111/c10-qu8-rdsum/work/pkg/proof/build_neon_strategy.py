import argparse,concurrent.futures,json,re,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);p.add_argument('--generate-only',action='store_true');a=p.parse_args();assert a.jobs==32
P=Path(__file__).resolve().parent;REPO=__import__('paths').REPO;R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
C=R/'Core';N=R/'NeonCore';S=R/'Strategy'
for d in [C,N,S]:d.mkdir()
for f in (P/'coq/Core').glob('*.v'):shutil.copy2(f,C/f.name)
shutil.copy2(P/'coq/NeonCore/Model.v',N/'Model.v')
for f in ['kernel_neon_array.strategies','neon_array_def.h']:shutil.copy2(P/'c/Neon'/f,S/f)
ENV=REPO/'.local/qcp/env-exec.sh';F=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(C),'Qu8Rdsum','-Q',str(N),'NeonCore','-Q',str(S),'NeonStrategy'];records=[]
def run(cmd,log,seconds=600):
 t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
 with (R/log).open('w') as stream:
  try:rc=subprocess.run(cmd,cwd=R,stdout=stream,stderr=subprocess.STDOUT,timeout=seconds,preexec_fn=limit).returncode
  except subprocess.TimeoutExpired:rc=124
 return dict(command=cmd,rc=rc,seconds=time.time()-t,log=log)
def coq(f):return run([str(ENV),*F,str(f)],f.parent.name+'-'+f.stem+'.log')
r=run([str(ENV),'StrategyCheck','--arch=64','--endian=little','--input-file='+str(S/'kernel_neon_array.strategies'),'--coq-output-dir='+str(S),'--coq-logic-path=NeonStrategy','-slp',str(S),'NeonStrategy'],'StrategyCheck.log');records.append(r)
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,scope='strategy generation',whole_kernel_verified=False,partial=True,commands=records),indent=2)+'\n')
if r['rc']:raise SystemExit(r['rc'])
proof=P/'c/Neon/kernel_neon_array_strategy_proof.v'
if proof.exists() and not a.generate_only:shutil.copy2(proof,S/proof.name)
else:
 (R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,scope='strategy generation only; proof pending',whole_kernel_verified=False,partial=True,commands=records),indent=2)+'\n');raise SystemExit(3)
for group in [[C/'Model.v'],[C/'MemoryModel.v',C/'ControlModel.v',C/'VectorModel.v'],[C/'ArrayWindow.v',C/'ProgramModel.v'],[C/'BoptModel.v'],[N/'Model.v'],[S/'kernel_neon_array_strategy_goal.v'],[S/'kernel_neon_array_strategy_proof.v'],[S/'kernel_neon_array_strategy_goal_check.v']]:
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:rs=list(ex.map(coq,group))
 records+=rs
 for r in rs:print(r['log'],r['rc'],flush=True)
 rc=max(r['rc'] for r in rs)
 (R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,scope='NEON full/mixed view strategy only',whole_kernel_verified=False,partial=True,commands=records),indent=2)+'\n')
 if rc:raise SystemExit(rc)
allowed={line.split('#')[0].strip().split()[0] for line in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()};short={s.rsplit('.',1)[-1] for s in allowed}
log=(R/'Strategy-kernel_neon_array_strategy_proof.log').read_text();names=set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',log,re.M))-{'Axioms'};bad=sorted(names-allowed-short)
if 'addr_of_arrow_field_inv' in log:bad.append('FORBIDDEN inverse')
(R/'assumptions.json').write_text(json.dumps(dict(assumptions=sorted(names),unexpected=bad),indent=2)+'\n')
rc=int(bool(bad))
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=rc,scope='NEON full/mixed view strategy only',whole_kernel_verified=False,partial=bool(rc),commands=records),indent=2)+'\n')
raise SystemExit(rc)
