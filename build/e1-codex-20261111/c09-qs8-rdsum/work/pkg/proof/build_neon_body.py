#!/usr/bin/env python3
import argparse,concurrent.futures as cf,json,re,shutil,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--support',required=True);a.add_argument('--unit',required=True);a.add_argument('--run-dir',required=True);a.add_argument('--generated',required=True);a.add_argument('--auto',action='store_true');a.add_argument('--strategies',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();U=Path(args.unit).resolve();records=[]
for f in Path(args.generated).resolve().glob('*.v'):shutil.copy2(f,D/f.name)
shutil.copy2(U/'Types.v',D/'Types.v')
for p in D.glob('*_goal.v'):
 t=re.sub(r'(?m)^Require Import (rdsum_strategy_(?:goal|proof))\.',r'Require Import RdsumStrategies.\1.',p.read_text());p.write_text(t)
flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(S),'','-Q',str(S/'rvv'),'VektoRvv','-Q',str(S/'spec'),'Qs8Rdsum','-Q',str(Path(args.strategies).resolve()),'RdsumStrategies','-Q',str(S/'neon'),'NeonLib','-Q',str(S/'common'),'CommonLib','-Q',str(D),'RdsumNeon'];E=R/'.local/qcp/env-exec.sh'
def run(file,limit=300):
 t=time.monotonic();cmd=['timeout',str(limit),'prlimit','--as=17179869184','--',str(E),*flags,file]
 r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(Path(file).stem+'.log')).write_text(r.stdout+r.stderr);item=dict(file=file,command=cmd,rc=r.returncode,seconds=time.monotonic()-t);records.append(item);print(file,r.returncode,flush=True);return r.returncode
rc=run('Types.v')
if not rc:rc=run('flat_goal.v',600)
if not rc and args.auto:
 names=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(D/'flat_goal.v').read_text(),re.M)
 header=f'''From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib NeonLibLengths NeonLibV16Facts.
Require Import NeonControlFacts NeonMemoryFacts NeonKernelFacts NeonGroupFacts NeonWindowFacts NeonOutputFacts NeonTailFacts NeonChainFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
'''
 files=[]
 for i,(name,goal) in enumerate(names):
  f=f'auto_{i:03}.v';files.append(f)
  (D/f).write_text(header+f'Lemma {name} : {goal}.\nProof. unfold {goal}; intros; pre_process; entailer_with ltac:(lia). Qed.\nPrint Assumptions {name}.\n')
 with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:list(ex.map(lambda f:run(f,120),files))
(D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,records=records,base_passed=rc==0,whole_kernel_verified=False),indent=2)+'\n');raise SystemExit(rc)
