#!/usr/bin/env python3
import argparse,json,shutil,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=8);a.add_argument('--run-dir',required=True);a.add_argument('--support',required=True);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();records=[]
flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(S/'spec'),'Qs8Rsum','-Q',str(D),'RsumStrategies']
def run(label,cmd):
 t=time.monotonic();r=subprocess.run(list(map(str,cmd)),capture_output=True,text=True,cwd=D)
 (D/(label+'.log')).write_text(r.stdout+r.stderr);records.append(dict(label=label,command=list(map(str,cmd)),rc=r.returncode,seconds=time.monotonic()-t));print(label,r.returncode,flush=True);return r.returncode
cmd=['timeout','120','prlimit','--as=68719476736','--',R/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/strategies/rsum.strategies'),'--coq-output-dir='+str(D),'--coq-logic-path=RsumStrategies'];rc=run('generate',cmd)
if not rc:
 shutil.copy2(P/'proof/strategies/rsum_strategy_proof.v',D/'rsum_strategy_proof.v')
 for file in ['rsum_strategy_goal.v','rsum_strategy_proof.v','rsum_strategy_goal_check.v']:
  rc=run(file,['timeout','600','prlimit','--as=34359738368','--',R/'.local/qcp/env-exec.sh',*flags,file])
  if rc:break
(D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,passed=rc==0,records=records),indent=2)+'\n');raise SystemExit(rc)
