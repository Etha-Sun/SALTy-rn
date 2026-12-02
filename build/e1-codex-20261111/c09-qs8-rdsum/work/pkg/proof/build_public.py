#!/usr/bin/env python3
import argparse,json,re,shutil,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--support',required=True);a.add_argument('--unit',required=True);a.add_argument('--vlen',type=int,required=True);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);U=Path(args.unit).resolve();S=Path(args.support).resolve();records=[]
for f in U.glob('*.v'):shutil.copy2(f,D/f.name)
ns='RdsumPublic'+str(args.vlen);E=R/'.local/qcp/env-exec.sh';flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(S/'spec'),'Qs8Rdsum','-Q',str(S/'rvv'),'VektoRvv','-Q',str(D),ns]
goal=next(D.glob('*_goal.v'));stem=goal.stem
names=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',goal.read_text(),re.M)
header=f'''From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From {ns} Require Import {stem}.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
'''
proof=header
for name,g in names:proof+=f'Lemma {name} : {g}.\nProof. unfold {g}; intros; pre_process; entailer_with ltac:(lia). Qed.\n'
(D/'PublicChecked.v').write_text(proof)
(D/'Final.v').write_text(f'From {ns} Require Import {stem} PublicChecked.\nModule Checked <: {stem}.VC_Correct.\nInclude PublicChecked.\nEnd Checked.\n'+''.join(f'Print Assumptions Checked.{n}.\n' for n,g in names))
rc=0
for file in [goal.name,'PublicChecked.v','Final.v']:
 cmd=['timeout','300','prlimit','--as=34359738368','--',str(E),*flags,file];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(file+'.log')).write_text(r.stdout+r.stderr);records.append(dict(file=file,command=cmd,rc=r.returncode,seconds=time.monotonic()-t));print(file,r.returncode,flush=True)
 if r.returncode:rc=r.returncode;break
(D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,passed=rc==0,whole_kernel_verified=False,vc_count=len(names),records=records),indent=2)+'\n');raise SystemExit(rc)
