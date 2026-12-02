"""Replay the published array strategy and its exact library proof source."""
import argparse, concurrent.futures, json, re, resource, shutil, subprocess, time
from pathlib import Path
from paths import REPO, LIB
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
N=R/'NeonLib';S=R/'Strategy';N.mkdir();S.mkdir();records=[]
for f in ['NeonLib.v','NeonLibFacts.v']:shutil.copy2(LIB/'neon'/f,N/f)
for f in ['neon_array.strategies','neon_array_def.h','neon_array_strategy_proof.v']:shutil.copy2(LIB/'neon/strategies'/f,S/f)
flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(N),'NeonLib','-Q',str(S),'neon_array']
def execute(cmd,label):
 start=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
 with (R/(label+'.log')).open('w') as log:
  try:rc=subprocess.run(cmd,cwd=R,stdout=log,stderr=subprocess.STDOUT,timeout=600,preexec_fn=limit).returncode
  except subprocess.TimeoutExpired:rc=124
 records.append(dict(command=cmd,rc=rc,seconds=time.time()-start,log=label+'.log',timeout_seconds=600,address_space_bytes=16*1024**3))
 (R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=rc,partial=True,whole_kernel_verified=False,scope='published NEON array strategy certificate only',commands=records),indent=2)+'\n')
 print(label,rc,flush=True)
 if rc:raise SystemExit(rc)
def coq(f):execute([str(REPO/'.local/qcp/env-exec.sh'),*flags,str(f)],f.stem)
execute([str(REPO/'.local/qcp/env-exec.sh'),'StrategyCheck','--arch=64','--endian=little','--input-file='+str(S/'neon_array.strategies'),'--coq-output-dir='+str(S),'--coq-logic-path=neon_array','-slp',str(S),'neon_array'],'StrategyCheck')
for group in [[N/'NeonLib.v'],[N/'NeonLibFacts.v'],[S/'neon_array_strategy_goal.v'],[S/'neon_array_strategy_proof.v'],[S/'neon_array_strategy_goal_check.v']]:
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(coq,group))
proof=(S/'neon_array_strategy_proof.v').read_text()
names=re.findall(r'^Lemma (neon_array_strategy\d+_correctness)\s*:',proof,re.M);assert names
expected=re.findall(r'^Definition (neon_array_strategy\d+)\s*', (S/'neon_array_strategy_goal.v').read_text(),re.M)
assert {x.removesuffix('_correctness') for x in names}==set(expected)
audit=S/'Audit.v';audit.write_text('Require neon_array.neon_array_strategy_proof.\n'+''.join('Print Assumptions neon_array.neon_array_strategy_proof.'+n+'.\n' for n in names));coq(audit)
allowed={line.split('#')[0].strip().split()[0] for line in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()}
text=(R/'Audit.log').read_text();axioms=set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',text,re.M))-{'Axioms'};bad=sorted(axioms-allowed)
assert 'addr_of_arrow_field_inv' not in text
(R/'assumptions.json').write_text(json.dumps(dict(assumptions=sorted(axioms),unexpected=bad),indent=2)+'\n')
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=int(bool(bad)),partial=bool(bad),whole_kernel_verified=False,scope='published NEON array strategy certificate only',rules=len(names),commands=records),indent=2)+'\n')
raise SystemExit(int(bool(bad)))
