#!/usr/bin/env python3
"""Reprove the actual R53 batch-count expression and its complete C-body VCs."""
import argparse,json,re,shutil,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--support',required=True);a.add_argument('--lowered',required=True);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();F=D/'frontend';records=[]
def run(label,cmd,cwd,expected=0):
 cmd=list(map(str,cmd));start=time.monotonic();r=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True)
 (D/(label+'.log')).write_text(r.stdout+r.stderr);records.append(dict(label=label,command=cmd,cwd=str(cwd),rc=r.returncode,expected_rc=expected,seconds=time.monotonic()-start))
 return r.returncode==expected
passed=run('frontend',[sys.executable,P/'proof/probe_floor.py','--lowered',Path(args.lowered).resolve(),'--run-dir',F],P,3)
if passed:
 passed=json.load(open(F/'status.json'))['frontend_generation_passed']
if passed:
 shutil.copy2(P/'proof/coq/FloorCountChecked.v',F/'FloorCountChecked.v')
 flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(S),'','-Q',str(S/'common'),'CommonLib','-Q',str(F),'FloorCount']
 for file in ('flat_goal.v','FloorCountChecked.v'):
  passed=run(file,['timeout','--kill-after=5s','300','prlimit','--as=17179869184','--',R/'.local/qcp/env-exec.sh',*flags,file],F)
  if not passed:break
if passed:
 names=re.findall(r'^Axiom (proof_of_\w+)\s*:',(F/'flat_goal.v').read_text(),re.M);assert len(names)==6
 (F/'Final.v').write_text('Require FloorCount.flat_goal FloorCount.FloorCountChecked.\nModule Actual : FloorCount.flat_goal.VC_Correct := FloorCount.FloorCountChecked.Checked.\n'+''.join('Print Assumptions Actual.'+n+'.\n' for n in names))
 passed=run('Final.v',['timeout','--kill-after=5s','300','prlimit','--as=17179869184','--',R/'.local/qcp/env-exec.sh',*flags,'Final.v'],F)
(D/'status.json').write_text(json.dumps(dict(command=[sys.executable,*sys.argv],passed=passed,jobs=32,total_fields=6,records=records,whole_kernel_verified=False),indent=2)+'\n')
sys.exit(0 if passed else 1)
