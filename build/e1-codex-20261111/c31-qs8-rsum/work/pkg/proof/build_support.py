#!/usr/bin/env python3
import argparse,json,subprocess,shutil,sys,time,resource,concurrent.futures
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=8);a.add_argument('--run-dir',required=True);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False)
for name,sub in [('NeonLib.v','neon'),('NeonV174Facts.v','neon'),('NeonLibFacts.v','neon'),('RvvModel.v','rvv')]:
 (D/sub).mkdir(exist_ok=True);shutil.copy2(L/sub/name,D/sub/name)
(D/'spec').mkdir()
for p in (P/'spec/coq').glob('*.v'):shutil.copy2(p,D/'spec'/p.name)
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(D/'neon'),'NeonLib','-Q',str(D/'rvv'),'VektoRvv','-Q',str(D/'spec'),'Qs8Rsum']
records=[]
def compile(p):
 cmd=['timeout','600','prlimit','--as=34359738368','--',str(R/'.local/qcp/env-exec.sh'),*flags,str(p)]
 t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True)
 (D/(p.stem+'.log')).write_text(r.stdout+r.stderr);records.append(dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t));return r.returncode
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:results=list(pool.map(compile,[D/'neon/NeonLib.v',D/'rvv/RvvModel.v']))
if not any(results):
 for p in [D/'neon/NeonV174Facts.v',D/'neon/NeonLibFacts.v',*[D/'spec'/n for n in ('Model.v','FastSep.v','MemoryFacts.v','Math.v','NeonMath.v','RvvState.v','RvvMath.v')]]:
  results.append(compile(p))
  if results[-1]:break
status=dict(command=[sys.executable,*sys.argv],records=records,support_passed=not any(results),partial=True,whole_kernel_verified=False,rc=1 if any(results)else 3,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(json.dumps(dict(rc=status['rc'])));sys.exit(status['rc'])
