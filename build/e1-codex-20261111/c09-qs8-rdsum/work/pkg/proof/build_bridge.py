#!/usr/bin/env python3
import argparse,json,shutil,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32;D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);records=[]
flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(D),'RdsumBridge'];E=R/'.local/qcp/env-exec.sh'
def run(label,cmd):
 t=time.monotonic();r=subprocess.run(list(map(str,cmd)),cwd=D,capture_output=True,text=True);(D/(label+'.log')).write_text(r.stdout+r.stderr);records.append(dict(label=label,command=list(map(str,cmd)),rc=r.returncode,seconds=time.monotonic()-t));print(label,r.returncode,flush=True);return r.returncode
rc=0
for stem,proof,module in [('output_scalar','OutputScalarChecked','CheckedOutputScalar'),('public_compare','CompareChecked','CheckedCompare')]:
 rc=run(stem+'-qcp',['timeout','120',E,'qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/c/Bridge'/(stem+'.c')),'--coq-output-dir='+str(D),'--coq-logic-path=RdsumBridge'])
 if rc:break
 shutil.copy2(P/'proof/coq'/(proof+'.v'),D/(proof+'.v'))
 import re
 names=re.findall(r'^Axiom (proof_of_\w+)\s*:',(D/(stem+'_goal.v')).read_text(),re.M)
 (D/('Final'+proof+'.v')).write_text('From RdsumBridge Require Import '+stem+'_goal '+proof+'.\nModule Actual : RdsumBridge.'+stem+'_goal.VC_Correct := '+proof+'.'+module+'.\n'+''.join('Print Assumptions Actual.'+n+'.\n' for n in names))
 for f in [stem+'_goal.v',proof+'.v','Final'+proof+'.v']:
  rc=run(f,['timeout','300','prlimit','--as=34359738368','--',E,*flags,f])
  if rc:break
 if rc:break
(D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,passed=rc==0,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(rc)
