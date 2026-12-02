#!/usr/bin/env python3
import argparse, concurrent.futures as cf, json, shutil, subprocess, sys, time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=32);args=a.parse_args()
assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False)
L=R/'build/e2e3-workers-20261106/intrinsics-v1.6.7'
(D/'rvv').mkdir()
(D/'neon').mkdir()
(D/'common').mkdir()
for name in ('CommonLib.v','FloorModel.v','FloorI64.v','FloorU64.v'):shutil.copy2(L/'common'/name,D/'common'/name)
for name in ('NeonLib.v','NeonLibFacts.v','NeonLibLengths.v','NeonLibV16Facts.v'):shutil.copy2(L/'neon'/name,D/'neon'/name)
(D/'spec').mkdir()
for p in (P/'spec/coq').glob('*.v'):shutil.copy2(p,D/'spec'/p.name)
for n in ('RvvModel.v',):shutil.copy2(L/'rvv'/n,D/'rvv'/n)
for n in ('C005Bounds.v','RvvLane.v','KernelFacts.v','KernelMemoryFacts.v','KernelVectorFacts.v','KernelOutputFacts.v','NeonControlFacts.v','NeonOriginalCountFacts.v','NeonR53Facts.v','NeonKernelFacts.v','NeonInitFacts.v','NeonMemoryFacts.v','NeonGroupFacts.v','NeonWindowFacts.v','NeonOutputFacts.v','NeonStoreFacts.v','NeonTailFacts.v','NeonChainFacts.v','NeonScalarFacts.v','NeonPointerFacts.v','NeonIterationFacts.v'):shutil.copy2(P/'proof/coq'/n,D/n)
flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(D),'','-Q',str(D/'rvv'),'VektoRvv','-Q',str(D/'spec'),'Qs8Rdsum','-Q',str(D/'neon'),'NeonLib','-Q',str(D/'common'),'CommonLib']
records=[]
def compile(p):
 cmd=['timeout','300','prlimit','--as=34359738368','--',str(R/'.local/qcp/env-exec.sh'),*flags,p];t=time.monotonic()
 r=subprocess.run(cmd,cwd=D,capture_output=True,text=True)
 (D/(Path(p).stem+'.log')).write_text(r.stdout+r.stderr)
 item=dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t,file=p);records.append(item);return r.returncode
with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:rc=list(ex.map(compile,['rvv/RvvModel.v','neon/NeonLib.v','C005Bounds.v','common/CommonLib.v','common/FloorModel.v']))
if all(x==0 for x in rc):
 with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:rc+=list(ex.map(compile,['RvvLane.v','neon/NeonLibFacts.v','neon/NeonLibLengths.v']))
if all(x==0 for x in rc):rc.append(compile('neon/NeonLibV16Facts.v'))
if all(x==0 for x in rc):rc.append(compile('common/FloorI64.v'))
if all(x==0 for x in rc):rc.append(compile('common/FloorU64.v'))
if all(x==0 for x in rc):
 for name in ('Model.v','MemoryModel.v','ArrayWindow.v','Spec.v','RvvState.v','NeonState.v'):
  rc.append(compile('spec/'+name))
  if rc[-1]:break
if all(x==0 for x in rc):
 shutil.copy2(P/'proof/coq/RvvFacts.v',D/'RvvFacts.v');rc.append(compile('RvvFacts.v'))
if all(x==0 for x in rc):
 for f in ('KernelFacts.v','KernelMemoryFacts.v','KernelVectorFacts.v','KernelOutputFacts.v','NeonControlFacts.v','NeonOriginalCountFacts.v','NeonR53Facts.v','NeonKernelFacts.v','NeonInitFacts.v','NeonMemoryFacts.v','NeonGroupFacts.v','NeonWindowFacts.v','NeonOutputFacts.v','NeonStoreFacts.v','NeonTailFacts.v','NeonChainFacts.v','NeonScalarFacts.v','NeonPointerFacts.v','NeonIterationFacts.v'):
  rc.append(compile(f))
  if rc[-1]:break
(D/'status.json').write_text(json.dumps(dict(passed=all(x==0 for x in rc),jobs=args.jobs,records=records),indent=2)+'\n')
for r in records:print(r['file'],r['rc'])
raise SystemExit(0 if all(x==0 for x in rc) else 1)
